import FCExact.SevenStep9

/-! One-block extensions checked by the Lean kernel. -/

namespace ThreeProblems.FCExact.Seven
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def cases10 : List (List Nat) := [[217065259035,217434359865,217457952825,217458935865,217458966585,185230492207,185246220847,185120852575,185120883295,185228956327,185230430887,185230492327,185246159531,185246220971,185246712491,217442746927,217458475567,217333107295,217333138015,217441211047,217442685607,217442747047,217458414251,217458475691,217458967211,217458967215,0,0,0,0,0,0,0,0,0]]

private theorem checked10 : checkLayer 7 keep10 positive blocks keep9.toList cases10 = true := by
  decide +kernel

theorem covers10 (red : ∀ row ∈ positive, ¬ HasDeficientExtension (unpack 7 row)) :
    Covers 7 10 keep10.toList :=
  next_layer (covers9 red) all_four red checked10

end ThreeProblems.FCExact.Seven
