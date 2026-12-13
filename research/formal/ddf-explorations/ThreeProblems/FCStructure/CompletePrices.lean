import FCAsym.Fractional

/-!
# Price constraints on the complete four-family on eight points

Adding the reciprocal demand inequalities for a four-set costs at least six.
Summing in the opposite order charges each inward price to exactly five
possible fourth points. The strict three-unit budget excludes the complete
four-family.
-/

namespace ThreeProblems.FCStructure
set_option maxRecDepth 10000

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open FCAsym

def completeEight : Family (Fin 8) := (Finset.univ : Finset (Fin 8)).powersetCard 4

theorem complete_eight_rejects_prices (L : Finset (Fin 8) → ℝ)
    (p : Finset (Fin 8) → Fin 8 → ℝ)
    (hL : ∀ c, c.card = 2 → 0 < L c)
    (hp : ∀ c, c.card = 2 → ∀ x, 0 ≤ p c x)
    (hs : ∀ c, c.card = 2 → (∑ x, p c x) < 3)
    (hc : ∀ g ∈ completeEight, ∀ c ⊆ g, c.card = 2 →
      L (g \ c) / L c ≤ ∑ x ∈ g \ c, p c x) : False := by
  have hu : FourUniform completeEight := fun g hg => (Finset.mem_powersetCard.mp hg).2
  have he : completeEight.Nonempty := by decide +kernel
  have pack : TriplePacking completeEight (fun _ => (1:ℝ)/5) := by
    refine ⟨fun _ _ => by norm_num, ?_⟩
    have count : ∀ t : Finset (Fin 8), t.card = 3 →
        (completeEight.filter (t ⊆ ·)).card = 5 := by decide +kernel
    intro t ht
    simp [count t ht]
  have h := packing_from_prices hu he pack L p hL hp hs hc
  have hg : completeEight.card = 70 := by decide +kernel
  have bound : (Fintype.card (Fin 8)).choose 2 = 28 := by decide +kernel
  have hd := (pairShadow_le completeEight).trans_eq bound
  simp only [Finset.sum_const, nsmul_eq_mul, hg] at h
  norm_num at h
  exact (show 28 < (pairShadow completeEight).card by exact_mod_cast h).not_ge hd

#print axioms complete_eight_rejects_prices

end ThreeProblems.FCStructure

