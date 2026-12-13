import FCDual.Masks
import FCDual.SingleCoordinate

/-!
# Two finite non-FC witnesses from the seeded layer tests

A pair of four-point layers can retain one reverse block. A fixed pair
joined to the edges of a complete three-by-three bipartite graph also
admits a strict separator. All margins are evaluated in the kernel.
-/

namespace FCDesign.Repairs

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCDual

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def repaired : Family (Fin 8) := maskFamily 8 [15,240,23,39,71,135,27,43,75,139,180]

private def basis (i : Fin 8) : Family (Fin 8) :=
  maskFamily 8 (![ [7,11], [7,11], [7,180], [11], [240,23,27,180],
    [240,39,43,180], [240,71,75], [240,135,139,180] ] i)

private def tests (i : Fin 8) := canonical (basis i) i

private def weight : Fin 8 → ℕ := ![65,65,29,24,8,8,2,8]

theorem reverse_repair : FourUniform repaired ∧ repaired.card = 11 ∧ PoonenNonFC repaired := by
  refine ⟨by unfold FourUniform; decide +kernel,by decide +kernel,?_⟩
  have mem : ∀ i, ∀ g ∈ repaired, g ∈ tests i := by decide +kernel
  apply strict_multiplier_excludes_poonen_weight repaired tests weight
  · intro i
    have closed := (stable_canonical (basis i) i).1
    exact ⟨closed,fun a ha g hg => closed a ha g (mem i g hg)⟩
  · decide +kernel

def threeByThree : Family (Fin 8) := maskFamily 8 [39,71,135,43,75,139,51,83,147]

private def bipartiteWeight : Fin 8 → ℕ := ![6,6,1,1,1,1,1,1]

theorem complete_three_by_three :
    FourUniform threeByThree ∧ threeByThree.card = 9 ∧ PoonenNonFC threeByThree := by
  refine ⟨by unfold FourUniform; decide +kernel,by decide +kernel,?_⟩
  apply strict_multiplier_excludes_poonen_weight threeByThree (canonical threeByThree)
    bipartiteWeight (stable_canonical threeByThree)
  decide +kernel

/-- The larger three-by-four product has two strengthened core tests.
Each core row in the integer separator has margin -12. Each of the
seven outer rows has margin -4. -/
def threeByFour : Family (Fin 9) := maskFamily 9
  [39,71,135,263,43,75,139,267,51,83,147,275]

private def coreTriples : Family (Fin 9) := maskFamily 9 [7,11,19]

private def fourTests (i : Fin 9) := canonical (if i.val < 2 then coreTriples else threeByFour) i

private def fourWeight : Fin 9 → ℕ := ![200,200,33,33,33,2,2,2,2]

theorem complete_three_by_four :
    FourUniform threeByFour ∧ threeByFour.card = 12 ∧ PoonenNonFC threeByFour := by
  refine ⟨by unfold FourUniform; decide +kernel,by decide +kernel,?_⟩
  have mem : ∀ i, ∀ g ∈ threeByFour, g ∈ fourTests i := by decide +kernel
  apply strict_multiplier_excludes_poonen_weight threeByFour fourTests fourWeight
  · intro i
    have closed := (stable_canonical (if i.val < 2 then coreTriples else threeByFour) i).1
    exact ⟨closed,fun a ha g hg => closed a ha g (mem i g hg)⟩
  · decide +kernel


end FCDesign.Repairs

