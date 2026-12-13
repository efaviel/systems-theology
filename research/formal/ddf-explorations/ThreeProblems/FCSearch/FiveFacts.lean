import FCSearch.FiveData
import FCExact.SevenData
import FCExact.EightData
import FCBulk.Supplement
import FCPositive.Subjects

namespace ThreeProblems.FCSearch.Five
open ThreeProblems.FCExact ThreeProblems.FCDual ThreeProblems.FCSearch.Clique
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0

inductive Source where
  | seven (i : Fin Seven.positive.size)
  | eight (i : Fin Eight.positive.size)
  | supp (i : Fin ThreeProblems.FCBulk.supplement.size)
  | nine (i : Fin 13)

def materialize : Source → Pattern
  | .seven i => ⟨7,Seven.positive[i.val]⟩
  | .eight i => ⟨8,Eight.positive[i.val]⟩
  | .supp i => ⟨8,ThreeProblems.FCBulk.supplement[i.val]⟩
  | .nine i => ⟨9,FCPositive.ninePatterns i⟩

local instance : NeZero Seven.positive.size := ⟨by decide⟩
local instance : NeZero Eight.positive.size := ⟨by decide⟩
local instance : NeZero ThreeProblems.FCBulk.supplement.size := ⟨by decide⟩

def references : List Source := [.eight 746, .eight 607, .eight 116, .eight 233, .eight 434, .eight 119, .eight 239, .seven 262, .seven 268, .seven 185, .seven 191, .seven 1, .eight 254, .supp 1405, .eight 0, .seven 192, .seven 93, .supp 56, .eight 198, .seven 196, .seven 259, .seven 235, .seven 94, .seven 70, .seven 8, .supp 118, .eight 42, .eight 13, .eight 828, .eight 769, .eight 138, .seven 33, .supp 54, .eight 127, .eight 150, .eight 826, .eight 387, .seven 6, .seven 132, .seven 12, .eight 88, .seven 232, .seven 241, .seven 249, .seven 265, .seven 250, .seven 198, .seven 150, .seven 207, .seven 130, .eight 653, .seven 186, .seven 275, .eight 77, .seven 247, .seven 219, .seven 151, .eight 140, .eight 197, .eight 97, .seven 65, .seven 157, .eight 23, .seven 209, .seven 89, .seven 135, .seven 160, .seven 51, .eight 660, .eight 34, .eight 594, .eight 232, .eight 617, .supp 187, .eight 766, .eight 794, .seven 95, .eight 277, .eight 94, .eight 424, .eight 611, .seven 23, .supp 183, .eight 314, .eight 236, .eight 366, .eight 606, .eight 654, .eight 506, .eight 619, .seven 78, .eight 407, .eight 752, .eight 697, .eight 732, .seven 38, .eight 814, .eight 56, .eight 379, .eight 739, .seven 41, .seven 148, .eight 183, .seven 221, .seven 25, .seven 28, .eight 237, .seven 263, .seven 156, .seven 113, .eight 501, .seven 308, .eight 200, .eight 149, .eight 612, .seven 179, .seven 114, .eight 598, .eight 538, .eight 95, .eight 680, .eight 811, .eight 888, .seven 212, .eight 885, .seven 174, .eight 733, .eight 639, .eight 895, .eight 184, .eight 271, .eight 599, .eight 574, .seven 288, .eight 776, .eight 549, .eight 833, .eight 534, .seven 312, .seven 279, .eight 687, .seven 315, .seven 270, .seven 331, .seven 336, .eight 115, .eight 65, .seven 277, .eight 911, .eight 912, .supp 680, .eight 66, .seven 13, .seven 271, .seven 292, .nine 2, .nine 7, .supp 681, .supp 193, .eight 240, .eight 738, .supp 328, .eight 650, .eight 700, .eight 168, .eight 275, .eight 220, .eight 887, .eight 927, .eight 802, .eight 573, .eight 719, .eight 496, .eight 910, .eight 402, .seven 97, .eight 121, .eight 307, .supp 60, .eight 404, .eight 431, .eight 924, .eight 931, .nine 9, .nine 8, .seven 257, .seven 269, .seven 237, .seven 173, .seven 137, .seven 184, .seven 203, .seven 66, .seven 188, .seven 117, .seven 121, .seven 40, .seven 215, .seven 139, .seven 84, .seven 86, .seven 73, .seven 122, .seven 260, .seven 67, .seven 118, .seven 22, .seven 330, .seven 316, .seven 246, .seven 100, .seven 36, .seven 201, .seven 337, .seven 327, .seven 286, .seven 276, .seven 195, .seven 4, .seven 124, .seven 323, .seven 159, .seven 109, .supp 27, .seven 294, .eight 135, .seven 293, .seven 240, .seven 50, .seven 243, .seven 42, .seven 164, .seven 90, .seven 320, .seven 80, .seven 231, .seven 165, .seven 248, .seven 126, .seven 161, .eight 773, .seven 175, .seven 256, .seven 183, .eight 681, .seven 202, .eight 448, .seven 210, .seven 242, .eight 892, .eight 429, .eight 921, .eight 303, .seven 153, .eight 754, .eight 546, .eight 480, .eight 747, .eight 278, .seven 57, .seven 88, .seven 301, .seven 342, .seven 311, .seven 313, .seven 310, .seven 190, .seven 9, .seven 181, .seven 223, .seven 58, .seven 45, .seven 131, .nine 11, .seven 197, .seven 264, .seven 205, .seven 63, .seven 199, .seven 62, .seven 177, .seven 328, .seven 333, .seven 317, .eight 3, .eight 139, .seven 284, .seven 298, .seven 180, .seven 171, .seven 252, .seven 341, .eight 69, .eight 321, .eight 276, .eight 98, .eight 143, .eight 161, .eight 162, .eight 25, .nine 5, .eight 938, .eight 587, .eight 801, .eight 313, .eight 364, .eight 265, .seven 125, .seven 76, .seven 32, .supp 745, .eight 126, .seven 146, .seven 234, .seven 79, .seven 187, .seven 34, .seven 43, .eight 210, .eight 211, .eight 215, .eight 875, .eight 934, .eight 936, .eight 279]

theorem references_match :
    db.toList.map (fun q => (q.n,q.blocks)) =
      (references.map materialize).map (fun q => (q.n,q.blocks)) := by decide +kernel

theorem patterns_positive
    (p7 : ∀ a ∈ Seven.positive, ¬ HasDeficientExtension (maskFamily 7 a))
    (p8 : ∀ a ∈ Eight.positive, ¬ HasDeficientExtension (maskFamily 8 a))
    (ps : ∀ a ∈ ThreeProblems.FCBulk.supplement, ¬ HasDeficientExtension (maskFamily 8 a))
    (p9 : ∀ i, ¬ HasDeficientExtension (maskFamily 9 (FCPositive.ninePatterns i))) :
    ∀ q ∈ db, ¬ HasDeficientExtension (maskFamily q.n q.blocks) := by
  intro q hq
  have mem : (q.n,q.blocks) ∈ db.toList.map (fun q => (q.n,q.blocks)) :=
    List.mem_map.mpr ⟨q,by simpa using hq,rfl⟩
  rw [references_match] at mem
  obtain ⟨p,hp,he⟩ := List.mem_map.mp mem
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
  have pos : ¬ HasDeficientExtension (maskFamily (materialize s).n (materialize s).blocks) := by
    cases s with
    | seven i => exact p7 _ (Array.getElem_mem i.isLt)
    | eight i => exact p8 _ (Array.getElem_mem i.isLt)
    | supp i => exact ps _ (Array.getElem_mem i.isLt)
    | nine i => exact p9 _
  have inj : Function.Injective (fun t : Pattern => (t.n,t.blocks)) := by
    rintro ⟨n,a⟩ ⟨m,b⟩ heq
    cases heq
    rfl
  rw [← inj he]
  exact pos
end ThreeProblems.FCSearch.Five


