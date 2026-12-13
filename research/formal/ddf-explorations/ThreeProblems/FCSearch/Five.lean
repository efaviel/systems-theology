import FCSearch.FiveStep1
import FCSearch.FiveStep5
import FCSearch.FiveStep9
import FCSearch.FiveStep12
import FCSearch.FiveFacts

namespace ThreeProblems.FCSearch.Five
open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Screen
open ThreeProblems.FCSearch.Augment ThreeProblems.FCSearch.Clique
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem all_checked : anchors.all (check db 10 5 pool) = true := by
  simp only [anchors, List.all_cons, List.all_nil, checked01, checked02, checked03, checked04, checked05, checked06, checked07, checked08, checked09, checked10, checked11, checked12, checked13, checked14, Bool.and_self]

theorem old_ranges : bases.all (fun r => r.all (fun a => decide (a < 2^9))) = true := by decide +kernel

/-- A five-fold augmentation of any one of the fourteen deletion rows
is positive as soon as the named smaller pattern certificates hold. -/
theorem degree_five {H : Family (Fin 10)} (hU : FourUniform H) {x : Fin 10}
    (degree : vertexDegree H x = 5)
    (covered : Covered (deleteVertexFamily x H) bases)
    (pos : ∀ q ∈ db, ¬ HasDeficientExtension (maskFamily q.n q.blocks)) :
    ¬ HasDeficientExtension H := by
  intro h
  obtain ⟨row,hrow,e,he⟩ := covered
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hrow
  obtain ⟨T,card,uniform,eq⟩ := normalized_augmentation x H hU (maskFamily 9 C.base) e he
  have old := List.all_eq_true.mp old_ranges _ (List.mem_map.mpr ⟨C,hC,rfl⟩)
  have exc := normalized pos (List.all_eq_true.mp all_checked _ hC)
    (fun a ha => of_decide_eq_true (List.all_eq_true.mp old a ha))
    full (card.trans degree) uniform
  apply exc
  rw [← eq]
  exact deficient_rename _ h

#print axioms degree_five
end ThreeProblems.FCSearch.Five
