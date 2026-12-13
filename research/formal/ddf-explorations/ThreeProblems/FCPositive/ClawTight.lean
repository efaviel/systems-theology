import FCPositive.ClawTerminal
import FCStructure.CommonSlice

namespace FCPositive.Claw

open ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open ThreeProblems.FCStructure.CommonLift
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

abbrev oldWeight (i : Fin 9) : ℕ := pointWeight weights i.val

theorem spans : ∀ i : Fin 9, ∃ E ∈ maskFamily 9 generators, i ∈ E := by
  decide +kernel

theorem generators_nonempty : (maskFamily 9 generators).Nonempty := by
  decide +kernel

theorem weight_sum : ∑ i, oldWeight i = 12 := by decide +kernel

theorem rootPoint : RootPoint (maskFamily 9 generators) oldWeight :=
  rootPoint_of_top_bottom spans terminal

theorem tight_contains_empty {D : Family (Fin 9)} (h : StableTest (maskFamily 9 generators) D)
    (ne : D.Nonempty) (tight : score oldWeight D = 0) : ∅ ∈ D := by
  by_contra miss
  exact (lt_irrefl (0 : ℤ)) (by simpa only [tight] using (rootPoint D h).2 ne miss)

#print axioms rootPoint
#print axioms tight_contains_empty

end FCPositive.Claw
