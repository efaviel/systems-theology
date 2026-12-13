import FCAsym.BlockLift
import FCAsym.Fractional
import FCUpper.BlockPaths

/-!
# A finite upper bound from simultaneous pair prices

The local four-point inequality, the price construction and the counting
argument together imply a strict inequality on the size of each nonempty
non-FC family. Taking the ceiling gives the forcing threshold on Fin n.
-/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

private theorem local_algebra : FourPriceInequality := by
  intro a b c d e f g h i j k l ha hb hc hd he hf hg hh hi hj hk hl
    s₁ s₂ s₃ s₄ s₅ s₆ o₁ o₂ o₃
  have p := Sunflower.block_price_algebra a b c d e f g h i j k l
    ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩ ⟨s₁,s₂,s₃,s₄,s₅,s₆⟩ ⟨o₁,o₂,o₃⟩
  linarith only [p]

variable {n : ℕ} {G : Family (Fin n)}

theorem nonfc_four_price_bound (hu : FourUniform G) (hne : G.Nonempty) (hn : PoonenNonFC G) :
    8 * G.card < 27 * n * (n-1) := by
  obtain ⟨L,p,hL,hp,hs,hc⟩ := Sunflower.nonfc_prices hn
  apply path_budget_eight_thirds hu hne p hp hs
  exact fun g hg => block_path_price local_algebra L p hL hp hs (hu g hg) (hc g hg)

/-- Every union-closed extension containing this many four-sets has an
abundant original point. The extension may introduce auxiliary points. -/
theorem price_forces (hu : FourUniform G) (hne : G.Nonempty)
    (large : 27 * n * (n-1) ≤ 8 * G.card) : ¬ HasDeficientExtension G := by
  intro hd
  have hn := (poonen_nonFC_iff_strict_separator G).2
    ((deficient_extension_iff_strict_separator G).1 hd)
  exact (nonfc_four_price_bound hu hne hn).not_ge large

/-- The integer ceiling of 27 n (n-1) / 8 suffices at every order n ≥ 2. -/
theorem fcFour_upper_27_8 (n : ℕ) (hn : 2 ≤ n) :
    fcFour n ≤ (27 * n * (n-1) + 7) / 8 := by
  apply (fc_four_forcing_threshold _ _).2
  intro G hu large
  have hit : 0 < 27 * n * (n-1) := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  exact price_forces hu (card_pos.mp (by omega)) (by omega)

/-- Bounds including the exceptional empty and singleton ground sets. -/
theorem fcFour_price_bounds (n : ℕ) :
    n^2 + 4 ≤ 4 * fcFour n + 3*n ∧ fcFour n ≤ max 1 ((27 * n * (n-1) + 7) / 8) := by
  refine ⟨fcFour_lower n,?_⟩
  by_cases hn : 2 ≤ n
  · exact (fcFour_upper_27_8 n hn).trans (le_max_right _ _)
  · rw [fcFour_of_lt_four (by omega : n < 4)]
    exact le_max_left _ _

end FCAsym

