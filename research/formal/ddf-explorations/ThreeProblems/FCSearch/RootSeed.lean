import FCSearch.RootChain
import FCSearch.AnchorLists
import FCExact.NineLower
import FCAnchors.DirectAll

/-! The size-thirteen cover suffices for the complete four-set threshold
on nine points and the deletion roots needed on ten points. -/

namespace ThreeProblems.FCSearch

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem deficient_roots_from_seed (seed : Covers 9 13 FCNineCover.keep13.toList) :
    Covers 9 13 Seven.bases := by
  intro H hu size bad
  obtain ⟨a,ha,e,he⟩ := seed H hu size bad
  have deficient := deficient_rename e bad
  rw [he] at deficient
  refine ⟨a,?_,e,he⟩
  rw [seven_deletions]
  exact (FCAnchors.all_thirteen a (by simpa using ha)).mp deficient

theorem nine_from_seed (seed : Covers 9 13 FCNineCover.keep13.toList) : fcFour 9 = 16 := by
  have roots := deficient_roots_from_seed seed
  rw [← RootChain.thirteen_roots] at roots
  exact le_antisymm (RootChain.cap (RootChain.step15 (RootChain.step14 roots))) FCExact.nine_lower

#print axioms nine_from_seed
end ThreeProblems.FCSearch
