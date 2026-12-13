import FastChiral.SharpFour
import FastChiral.TwoEnds
import Core.TwoByTwoPresentation

namespace FastChiral.SharpFour

open ThreeProblems.Core.TwoByTwoAnchor
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def order : DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness.CausalSet (Fin 14) where
  before := r
  irrefl := irreflexive
  trans := fun h j => transitive _ _ _ h j
  finiteDiamond _ _ := Set.toFinite _

private theorem minimum_iff : ∀ x : Fin 14, (∀ y,¬r y x) ↔ x=0 ∨ x=1 := by decide +kernel

private theorem maximum_iff : ∀ x : Fin 14, (∀ y,¬r x y) ↔ x=12 ∨ x=13 := by decide +kernel

theorem shape : NoFour r ∧ (bottoms r).ncard=2 ∧ (tops r).ncard=2 ∧ Disjoint (bottoms r) (tops r) := by
  have lo : bottoms r=({0,1} : Set (Fin 14)) := by
    ext x
    exact minimum_iff x
  have hi : tops r=({12,13} : Set (Fin 14)) := by
    ext x
    exact maximum_iff x
  rw [lo,hi]
  refine ⟨?_,Set.ncard_pair (by decide),Set.ncard_pair (by decide),?_⟩
  · unfold NoFour
    decide +kernel
  · rw [Set.disjoint_left]
    rintro x (rfl|rfl) <;> decide

theorem distinctFive : ¬SameDeck r reversed 5 := by
  intro deck
  obtain ⟨short,lo,hi,separate⟩ := shape
  obtain ⟨T,B,⟨e⟩⟩ := presentation r short lo hi separate
  exact chiral (TwoEnds.selfDual T B e (fun h j => transitive _ _ _ h j) deck (by decide))

#print axioms distinctFive

end FastChiral.SharpFour
