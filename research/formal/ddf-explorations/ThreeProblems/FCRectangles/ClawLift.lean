import FCRectangles.ClawMargin
import FCRectangles.MarginBridge
import FCStructure.CommonLift

namespace ThreeProblems.FCRectangles.ClawMargin

open FCDual FCDual.Residual FCStructure.CommonLift
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

abbrev oldWeight (i : Fin 9) : Nat := pointWeight weights i.val

theorem terminal (D : Family (Fin 9)) (stable : StableTest (maskFamily 9 generators) D) :
    (if Finset.univ ∈ D then (1 : Int) else 0) - (if ∅ ∈ D then 1 else 0) ≤ score oldWeight D :=
  terminal_of_correction margin D stable

theorem rootPoint : RootPoint (maskFamily 9 generators) oldWeight :=
  rootPoint_of_correction (by decide +kernel) margin

theorem embedded {γ : Type} [Fintype γ] [DecidableEq γ] {t : Nat} (ht : 12288 ≤ t)
    (e : Fin 9 ⊕ Fin t ↪ γ) (G : Family γ)
    (copies : ∀ E ∈ maskFamily 9 generators, ∀ y : Fin t, (E.disjSum {y}).map e ∈ G) :
    ¬ PoonenNonFC G := by
  have nonempty : (maskFamily 9 generators).Nonempty := by decide +kernel
  have weight : ∑ i, oldWeight i = 12 := by decide +kernel
  apply from_rootPoint nonempty (w := oldWeight) _ rootPoint _ e G copies
  · rw [weight]
    decide
  · simpa only [Fintype.card_fin,weight,show (2 : Nat)^(9+1)*12 = 12288 by decide +kernel] using ht

#print axioms rootPoint
#print axioms embedded

end ThreeProblems.FCRectangles.ClawMargin

