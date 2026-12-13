import FCRectangles.Claw3
import FCRectangles.ClawShape

/-! Every embedded claw with at least three common satellites is FC. -/

namespace ThreeProblems.FCRectangles.ClawThreeLift

open FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem embedded {γ : Type} [Fintype γ] [DecidableEq γ] {t : Nat} (ht : 3 ≤ t)
    (e : Fin 9 ⊕ Fin t ↪ γ) (G : Family γ)
    (copies : ∀ E ∈ maskFamily 9 [7,25,98,388], ∀ y : Fin t, (E.disjSum {y}).map e ∈ G) :
    ¬PoonenNonFC G :=
  ClawShape.atLeastThree ht Claw3.positive e G copies

#print axioms embedded

end ThreeProblems.FCRectangles.ClawThreeLift
