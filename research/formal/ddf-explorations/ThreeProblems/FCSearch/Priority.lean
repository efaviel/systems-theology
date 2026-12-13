import FCSearch.SixFacts
import FCSearch.SevenFacts
import FCBulk.PriorityData

/-! The eight-point sources used by the three ten-point augmentations. -/

namespace ThreeProblems.FCSearch.Priority

open ThreeProblems.FCSearch.Clique ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def linked (ids : List Nat) (s : Five.Source) : Bool :=
  match s with
  | .seven _ | .nine _ => true
  | .eight i => decide (345+i.val ∈ ids ∧
      FCBulk.smallEightRow (345+i.val) = ThreeProblems.FCExact.Eight.positive[i.val])
  | .supp i => decide (1284+i.val ∈ ids ∧
      FCBulk.smallEightRow (1284+i.val) = FCBulk.supplement[i.val])

abbrev SevenPositive := ∀ a ∈ ThreeProblems.FCExact.Seven.positive,
  ¬ HasDeficientExtension (maskFamily 7 a)

abbrev EightPositive (ids : List Nat) := ∀ i ∈ ids,
  ¬ HasDeficientExtension (maskFamily 8 (FCBulk.smallEightRow i))

abbrev NinePositive := ∀ i, ¬ HasDeficientExtension (maskFamily 9 (FCPositive.ninePatterns i))

theorem patterns {db : Array Pattern} {refs : List Five.Source} {ids : List Nat}
    (matchDb : db.toList.map (fun q => (q.n,q.blocks)) =
      (refs.map Five.materialize).map (fun q => (q.n,q.blocks)))
    (checked : refs.all (linked ids) = true)
    (p7 : SevenPositive) (p8 : EightPositive ids) (p9 : NinePositive) :
    ∀ q ∈ db, ¬ HasDeficientExtension (maskFamily q.n q.blocks) := by
  intro q hq
  have mem : (q.n,q.blocks) ∈ db.toList.map (fun r => (r.n,r.blocks)) :=
    List.mem_map.mpr ⟨q,by simpa using hq,rfl⟩
  rw [matchDb] at mem
  obtain ⟨t,ht,he⟩ := List.mem_map.mp mem
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  have link := List.all_eq_true.mp checked s hs
  have st : ¬ HasDeficientExtension (maskFamily (Five.materialize s).n (Five.materialize s).blocks) := by
    cases s with
    | seven i => exact p7 _ (Array.getElem_mem i.isLt)
    | nine i => exact p9 i
    | eight i =>
      obtain ⟨hi,eq⟩ := of_decide_eq_true link
      have pos := p8 _ hi
      rw [eq] at pos
      exact pos
    | supp i =>
      obtain ⟨hi,eq⟩ := of_decide_eq_true link
      have pos := p8 _ hi
      rw [eq] at pos
      exact pos
  exact (congrArg (fun t : Nat × List Nat => ¬HasDeficientExtension (maskFamily t.1 t.2)) he).mp st

private theorem five_link : Five.references.all (linked FCBulk.degreeFiveEightIDs) = true := by decide +kernel
private theorem six_link : Six.references.all (linked FCBulk.smallEightIDs) = true := by decide +kernel
private theorem seven_link : Seven.references.all (linked FCBulk.smallEightIDs) = true := by decide +kernel

theorem five (p7 : SevenPositive) (p8 : EightPositive FCBulk.degreeFiveEightIDs) (p9 : NinePositive) :
    ∀ q ∈ Five.db, ¬HasDeficientExtension (maskFamily q.n q.blocks) :=
  patterns Five.references_match five_link p7 p8 p9

theorem six (p7 : SevenPositive) (p8 : EightPositive FCBulk.smallEightIDs) (p9 : NinePositive) :
    ∀ q ∈ Six.db, ¬HasDeficientExtension (maskFamily q.n q.blocks) :=
  patterns Six.references_match six_link p7 p8 p9

theorem seven (p7 : SevenPositive) (p8 : EightPositive FCBulk.smallEightIDs) (p9 : NinePositive) :
    ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks) :=
  patterns Seven.references_match seven_link p7 p8 p9

#print axioms five
#print axioms six
#print axioms seven
end ThreeProblems.FCSearch.Priority
