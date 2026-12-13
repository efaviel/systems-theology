import FCPositive.ClawTight
import FCStructure.CommonLift

namespace FCPositive.Claw

open ThreeProblems.FCDual
open ThreeProblems.FCStructure.CommonLift
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-- One common satellite for each of the four claw triples, repeated over the same points. -/
theorem embedded {γ : Type} [Fintype γ] [DecidableEq γ] {t : ℕ} (ht : 12288 ≤ t)
    (e : Fin 9 ⊕ Fin t ↪ γ) (G : Family γ)
    (copies : ∀ E ∈ maskFamily 9 generators, ∀ y : Fin t, (E.disjSum {y}).map e ∈ G) :
    ¬ PoonenNonFC G := by
  apply from_rootPoint generators_nonempty (w := oldWeight) _ rootPoint _ e G copies
  · rw [weight_sum]
    decide
  · rw [Fintype.card_fin, Fintype.card_fin, weight_sum]
    norm_num
    exact ht

#print axioms embedded

end FCPositive.Claw
