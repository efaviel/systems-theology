import FCExact.EightData
import FCExact.SevenData
import FCExact.Consequences

/-! Lookup of seven- and eight-point positive patterns. -/

namespace ThreeProblems.FCExact.Eight
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0


instance : NeZero Seven.positive.size := ⟨by decide +kernel⟩
instance : NeZero positive.size := ⟨by decide +kernel⟩

inductive Source where
  | seven (i : Fin Seven.positive.size)
  | eight (i : Fin positive.size)


def selected : Source → List Nat
  | .seven i => Seven.positive[i.val]
  | .eight i => positive[i.val]

private theorem seven_bounds : Seven.positive.toList.all
    (fun r => r.all (fun a => decide (a < 128))) = true := by decide +kernel

theorem selected_positive (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ positive, ¬HasDeficientExtension (unpack 8 r))
    (src : Array Source) :
    ∀ r ∈ src.map selected, ¬HasDeficientExtension (unpack 8 r) := by
  intro r hr
  obtain ⟨s,_,rfl⟩ := Array.mem_map.mp hr
  cases s with
  | eight i => exact red8 _ (Array.getElem_mem i.isLt)
  | seven i =>
    apply lift_positive _ (red7 _ (Array.getElem_mem i.isLt))
    intro a ha
    have allBounds := List.all_eq_true.mp seven_bounds (Seven.positive[i.val])
      (by simp)
    exact of_decide_eq_true (List.all_eq_true.mp allBounds a ha)

end ThreeProblems.FCExact.Eight


