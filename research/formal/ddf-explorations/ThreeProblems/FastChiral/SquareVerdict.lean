import FastChiral.ForkCount
import DeckLocal.DeletionBounds

namespace FastChiral.Squares

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def reversed (x y : Fin 14) : Prop := candidate y x

instance : DecidableRel reversed := fun x y => by unfold reversed; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem forwardCount : forkCount candidate=64 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem reverseCount : forkCount reversed=62 := by decide +kernel

theorem distinctFive : ¬SameDeck candidate reversed 5 := by
  intro h
  have eq := forkCount_agrees h
  rw [forwardCount,reverseCount] at eq
  contradiction

theorem distinctNine : ¬SameDeck candidate reversed 9 :=
  fun h => distinctFive (DeckLocal.Deletion.sameDeck_mono h (by decide) (by decide))

theorem chiral : ¬Nonempty (candidate ≃r reversed) := by
  rintro ⟨e⟩
  exact distinctFive (DeckLocal.Deletion.sameDeck_of_induced (DeckLocal.Deletion.induced_iso e 5))

#print axioms distinctNine
#print axioms chiral

end FastChiral.Squares
