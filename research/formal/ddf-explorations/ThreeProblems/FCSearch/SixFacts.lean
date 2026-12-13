import FCSearch.SixData
import FCSearch.Residual

namespace ThreeProblems.FCSearch.Six
open ThreeProblems.FCDual ThreeProblems.FCExact ThreeProblems.FCSearch.Clique
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0

local instance : NeZero ThreeProblems.FCExact.Seven.positive.size := ⟨by decide⟩
local instance : NeZero Eight.positive.size := ⟨by decide⟩
local instance : NeZero ThreeProblems.FCBulk.supplement.size := ⟨by decide⟩

def references : List Five.Source := [.seven 6, .eight 13, .eight 42, .eight 0, .seven 132, .eight 746, .eight 814, .seven 148, .eight 140, .seven 95, .eight 138, .seven 38, .seven 93, .eight 183, .eight 887, .eight 888, .eight 23, .seven 41, .eight 95, .eight 94, .seven 288, .eight 885, .seven 65, .seven 177, .seven 315, .seven 33, .seven 221, .seven 192, .seven 298, .seven 275, .supp 56, .supp 54, .seven 186, .eight 3, .seven 310, .seven 179, .eight 733, .seven 114, .seven 157, .eight 429, .seven 156, .seven 219, .eight 639, .seven 151, .eight 496, .seven 180, .seven 171, .seven 263, .seven 247, .seven 270, .seven 252, .seven 12, .eight 277, .seven 25, .seven 23, .seven 312, .eight 895, .seven 331, .seven 336, .seven 28, .seven 279, .eight 912, .eight 911, .seven 341, .seven 258, .seven 266, .seven 238, .seven 222, .seven 178, .seven 261, .seven 236, .seven 244, .seven 265, .seven 209, .seven 51, .eight 279, .eight 98, .eight 762, .seven 29, .seven 234, .seven 61, .seven 250, .seven 89, .eight 613, .seven 196, .seven 94, .nine 2, .seven 251, .seven 101, .seven 325, .seven 79, .seven 293, .seven 292, .seven 125, .seven 76, .seven 324, .nine 12, .nine 6, .seven 342, .seven 165, .seven 187, .seven 278, .eight 282, .seven 34, .seven 299, .seven 184, .seven 122, .seven 73, .seven 121, .seven 117, .seven 271, .seven 246, .seven 182, .seven 137, .seven 143, .seven 248, .seven 87, .seven 337, .seven 118, .seven 86, .seven 164, .seven 320, .seven 242, .seven 207, .eight 293, .eight 414, .seven 230, .seven 338, .seven 84, .seven 42, .seven 11, .seven 262, .eight 612, .seven 135, .seven 183, .seven 210, .seven 13, .eight 654, .supp 182, .eight 664, .eight 9, .eight 220, .eight 150, .seven 82, .eight 773, .seven 60, .seven 58, .seven 45, .seven 223, .eight 938, .seven 284, .seven 199, .seven 333, .seven 264, .seven 62, .seven 317, .seven 197, .seven 205, .seven 57, .seven 63, .seven 328, .eight 77, .eight 34, .eight 139, .eight 924, .eight 232, .seven 78, .eight 435, .eight 404, .eight 240, .eight 275, .eight 910, .eight 909, .eight 925, .eight 931, .seven 81, .eight 239, .seven 131, .eight 45, .nine 5, .seven 318, .eight 69, .seven 181, .seven 24, .eight 739, .eight 436, .seven 43, .supp 680, .eight 212, .eight 25, .seven 32, .seven 273, .seven 267, .seven 170, .seven 108, .seven 260, .eight 841, .eight 926, .eight 903, .eight 930, .seven 88, .seven 146, .eight 301, .seven 228, .eight 136, .seven 285, .seven 39, .eight 454, .seven 305, .seven 280, .eight 905, .eight 913, .seven 115, .eight 831, .seven 334, .seven 152]

theorem references_match : db.toList.map (fun q => (q.n,q.blocks)) =
    (references.map Five.materialize).map (fun q => (q.n,q.blocks)) := by decide +kernel

theorem patterns_positive
    (p7 : ∀ r ∈ ThreeProblems.FCExact.Seven.positive, ¬HasDeficientExtension (maskFamily 7 r))
    (p8 : ∀ r ∈ Eight.positive, ¬HasDeficientExtension (maskFamily 8 r))
    (ps : ∀ r ∈ ThreeProblems.FCBulk.supplement, ¬HasDeficientExtension (maskFamily 8 r))
    (p9 : ∀ i, ¬HasDeficientExtension (maskFamily 9 (FCPositive.ninePatterns i))) :
    ∀ q ∈ db, ¬HasDeficientExtension (maskFamily q.n q.blocks) :=
  Residual.database_positive references_match p7 p8 ps p9

end ThreeProblems.FCSearch.Six
