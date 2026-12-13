import FCSearch.RootSeed
import FCNineCover.Data14

/-! The eighteen classified thirteen-block cases imply the original
243-row fourteen-block catalogue through the four deficient representatives. -/

namespace ThreeProblems.FCNineCover.NominalByRoots

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch

private theorem listed : RootChain.roots14.toList.all (fun r => keep14.contains r) := by
  decide +kernel

theorem covers14 (base : Covers 9 13 keep13.toList) : Covers 9 14 keep14.toList := by
  have roots := deficient_roots_from_seed base
  rw [← RootChain.thirteen_roots] at roots
  intro H uniform card bad
  obtain ⟨r,hr,eq⟩ := RootChain.step14 roots H uniform card bad
  exact ⟨r,by simpa using List.all_eq_true.mp listed r hr,eq⟩

#print axioms covers14

end ThreeProblems.FCNineCover.NominalByRoots
