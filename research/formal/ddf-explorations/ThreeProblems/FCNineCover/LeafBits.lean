import FCNineCover.DoubleCharts

namespace ThreeProblems.FCNineCover.Double

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCDual
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def eraseBit (a v : Nat) : Nat := a%2^v ||| ((a >>> (v+1)) <<< v)

theorem eraseBit_spec (a : Fin 512) (v : Fin 9) :
    maskSet 8 (eraseBit a.val v.val) = pullbackSet v (maskSet 9 a.val) := by
  ext j
  rw [mem_maskSet]
  simpa only [pullbackSet,Finset.mem_filter,Finset.mem_univ,true_and,mem_maskSet] using
    (show ∀ (i : Fin 512) (w : Fin 9) (z : Fin 8),
      (eraseBit i.val w.val).testBit z.val = true ↔ i.val.testBit (w.succAbove z).val = true
      from by decide +kernel) a v j

end ThreeProblems.FCNineCover.Double

