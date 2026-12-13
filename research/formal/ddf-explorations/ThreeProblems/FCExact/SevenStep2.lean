import FCExact.SevenStep1

/-! One-block extensions checked by the Lean kernel. -/

namespace ThreeProblems.FCExact.Seven
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def cases2 : List (List Nat) := [[144202825728,144706142208,108221564930,108223531010,108223561730,150745939968,116274628610,116276594690,116276625410,116652115970,116654082050,116654112770,116669288452,116669349892,116669841412,215170449408,212911392770,212913358850,212913389570,213288880130,213290846210,213290876930,213306052612,213306114052,213306605572,217315411970,217317378050,217317408770,217332584452,217332645892,217333137412,217458413572,217458475012,217458966532,0]]

private theorem checked2 : checkLayer 7 keep2 #[] blocks keep1.toList cases2 = true := by
  decide +kernel

theorem covers2_any : Covers 7 2 keep2.toList :=
  next_layer covers1_any all_four (by simp) checked2

theorem covers2 (_red : ∀ row ∈ positive, ¬HasDeficientExtension (unpack 7 row)) :
    Covers 7 2 keep2.toList := covers2_any

end ThreeProblems.FCExact.Seven
