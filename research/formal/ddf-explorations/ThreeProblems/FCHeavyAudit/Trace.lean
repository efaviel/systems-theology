import FCUpper.NinePetal

/-! Sharp three-point costs in an outside slice whose top is absent. -/
namespace FCHeavyAudit.Cube
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Sunflower Finset

set_option maxHeartbeats 2000000

private def cost (B : Family (Fin 3)) (c p : Finset (Fin 3)) (a b : ℕ) :=
  a*(low B p).card + b*(low B c).card

/-- Every top-absent union-closed three-cube pays at most 32 at either
normalization. Vertex zero is the singleton in each pattern. -/
theorem trace_cost : ∀ (B : Family (Fin 3)),
    (∀ u ∈ B, ∀ v ∈ B, u ∪ v ∈ B) → (univ : Finset (Fin 3)) ∉ B →
    cost B {0} {1,2} 16 5 ≤ 32 ∧ cost B {1,2} {0} 8 7 ≤ 32 := by
  decide +kernel

theorem cost_attained :
    cost {∅,{0}} {0} {1,2} 16 5 = 32 ∧
      cost {∅,{1},{2},{1,2}} {1,2} {0} 8 7 = 32 := by decide +kernel

end FCHeavyAudit.Cube

#print axioms FCHeavyAudit.Cube.trace_cost
