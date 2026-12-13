import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

/-!
# A strict one-bit step from any suboptimal proper pineapple

The two central parameters can tie. The hypothesis therefore compares
Kemeny values. Outside that central pair
the forward-difference estimates determine the improving direction.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

set_option maxHeartbeats 2500000

private theorem flip_middle (xs ys : List Bool) (b : Bool) :
    flipBitAt (xs ++ b :: ys) xs.length = xs ++ (!b) :: ys := by
  have hd : (xs ++ b :: ys).drop (xs.length+1) = ys := by
    rw [show xs ++ b :: ys = (xs ++ [b]) ++ ys by simp,
        show xs.length+1 = (xs ++ [b]).length by simp, List.drop_left]
  simp [flipBitAt, hd]

/-- Both directions of the step connecting consecutive proper parameters.
The bit at index r is after the initial 01 and before the terminal hub. -/
theorem pineapple_adjacent_flips (n r : ℕ) (hr : 2 ≤ r) (hn : r+2 < n) :
    flipBitAt (pineappleCode n r) r = pineappleCode n (r+1) ∧
    flipBitAt (pineappleCode n (r+1)) r = pineappleCode n r := by
  let xs := [false] ++ List.replicate (r-1) true
  let ys := List.replicate (n-1-(r+1)) false ++ [true]
  have hl : xs.length = r := by simp [xs]; omega
  have h₁ : pineappleCode n r = xs ++ false :: ys := by
    unfold pineappleCode
    rw [show n-1-r = n-1-(r+1)+1 by omega, List.replicate_succ]
    simp [xs,ys]
  have hrep : List.replicate r true = List.replicate (r-1) true ++ [true] := by
    have hp := List.replicate_add (r-1) 1 true
    rw [show r-1+1 = r by omega] at hp
    exact hp
  have h₂ : pineappleCode n (r+1) = xs ++ true :: ys := by
    unfold pineappleCode
    rw [Nat.add_sub_cancel,hrep]
    simp [xs,ys]
  rw [h₁,h₂,← hl]
  exact ⟨flip_middle xs ys false,flip_middle xs ys true⟩

private theorem selector_candidates (n : ℕ) :
    let k := Nat.sqrt (2*(n-1))
    optimalPineappleR n = k-1 ∨ optimalPineappleR n = k := by
  unfold optimalPineappleR
  dsimp only
  split <;> simp

/-- The improving neighboring parameter lies strictly closer to the
the core combinatorics layer selector, including when there are two maximizing parameters. -/
theorem pineapple_parameter_ascent (n r : ℕ) (hr : 2 ≤ r) (hn : r+1 < n)
    (hsub : graphK (thresholdGraph (pineappleCode n r)) <
      graphK (thresholdGraph (pineappleCode n (optimalPineappleR n)))) :
    let s := optimalPineappleR n
    (r < s ∧ graphK (thresholdGraph (pineappleCode n r)) <
      graphK (thresholdGraph (pineappleCode n (r+1)))) ∨
    (s < r ∧ graphK (thresholdGraph (pineappleCode n r)) <
      graphK (thresholdGraph (pineappleCode n (r-1)))) := by
  let s := optimalPineappleR n
  let t := n-1
  let k := Nat.sqrt (2*t)
  have hs : 2 ≤ s ∧ s+1 < n := by
    obtain ⟨hl,hu,_⟩ := breen_conjecture_3_13_exact_optimal_pineapple_selector n (by omega)
    exact ⟨hl,hu⟩
  have hc : s = k-1 ∨ s = k := selector_candidates n
  have hne : r ≠ s := by
    intro he
    rw [show r = optimalPineappleR n from he] at hsub
    exact lt_irrefl _ hsub
  have ht : 0 < (t : ℚ) := by exact_mod_cast (show 0 < t by omega)
  rcases lt_or_gt_of_ne hne with h|h
  · refine Or.inl ⟨h,?_⟩
    by_cases hadj : r+1 = s
    · rw [hadj]
      exact hsub
    have hle : r+2 ≤ k := by omega
    have hsq : (r+2)*(r+2) ≤ 2*t :=
      (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le _)
    have hsq' : ((r : ℚ)+2)^2 ≤ 2*(t : ℚ) := by
      rw [sq]
      exact_mod_cast hsq
    rw [(kemenyCode_pineapple_eq_pineappleK n r hr hn).2,
        (kemenyCode_pineapple_eq_pineappleK n (r+1) (by omega) (by omega)).2,
        Nat.cast_add, Nat.cast_one]
    exact pineappleK_fwd_diff_pos t r (by exact_mod_cast (show 1 ≤ r by omega)) ht hsq'
  · refine Or.inr ⟨h,?_⟩
    by_cases hadj : r-1 = s
    · rw [hadj]
      exact hsub
    have hle : k+1 ≤ r-1+1 := by omega
    have hsq : 2*t ≤ (r-1+1)*(r-1+1) :=
      (Nat.lt_succ_sqrt _).le.trans (Nat.mul_le_mul hle hle)
    have hsq' : 2*(t : ℚ) ≤ (((r-1 : ℕ) : ℚ)+1)^2 := by
      rw [sq]
      exact_mod_cast hsq
    rw [(kemenyCode_pineapple_eq_pineappleK n r hr hn).2,
        (kemenyCode_pineapple_eq_pineappleK n (r-1) (by omega) (by omega)).2]
    have hp := pineappleK_fwd_diff_neg t ((r-1 : ℕ) : ℚ)
      (by exact_mod_cast (show 1 ≤ r-1 by omega)) ht hsq'
    rw [← Nat.cast_succ, show (r-1).succ = r by omega] at hp
    exact hp

/-- An actual legal one-bit neighbor of the same order and with the same
01 prefix. No strict step is demanded from either member of an optimal tie. -/
theorem pineapple_neighbor_ascent (n r : ℕ) (hr : 2 ≤ r) (hn : r+1 < n)
    (hsub : graphK (thresholdGraph (pineappleCode n r)) <
      graphK (thresholdGraph (pineappleCode n (optimalPineappleR n)))) :
    ∃ s i : ℕ, 2 ≤ s ∧ s+1 < n ∧ (r+1 = s ∨ s+1 = r) ∧
      2 ≤ i ∧ i+1 < n ∧ flipBitAt (pineappleCode n r) i = pineappleCode n s ∧
      graphK (thresholdGraph (pineappleCode n r)) <
        graphK (thresholdGraph (flipBitAt (pineappleCode n r) i)) := by
  obtain ⟨hl,hu,_⟩ := breen_conjecture_3_13_exact_optimal_pineapple_selector n (by omega)
  rcases pineapple_parameter_ascent n r hr hn hsub with ⟨hs,h⟩|⟨hs,h⟩
  · have he := (pineapple_adjacent_flips n r hr (by omega)).1
    exact ⟨r+1,r,by omega,by omega,Or.inl rfl,hr,hn,he,by rwa [he]⟩
  · have he := (pineapple_adjacent_flips n (r-1) (by omega) (by omega)).2
    rw [show r-1+1 = r by omega] at he
    exact ⟨r-1,r-1,by omega,by omega,Or.inr (by omega),by omega,by omega,he,by rwa [he]⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
