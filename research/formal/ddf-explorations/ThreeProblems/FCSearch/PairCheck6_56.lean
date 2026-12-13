import FCSearch.PairRows0
import FCSearch.PairSubject
import FCSearch.TenMoves
import FCSearch.PackedSix

namespace ThreeProblems.FCSearch.PairedRows
open ThreeProblems.FCDual ThreeProblems.FCSearch.PairSubject
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56) 0 58 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry0 : Hyper.RangePasses (entryAt batch6_56) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry6 : Hyper.RangePasses (entryAt batch6_56) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry12 : Hyper.RangePasses (entryAt batch6_56) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry18 : Hyper.RangePasses (entryAt batch6_56) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry24 : Hyper.RangePasses (entryAt batch6_56) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry30 : Hyper.RangePasses (entryAt batch6_56) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry36 : Hyper.RangePasses (entryAt batch6_56) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry42 : Hyper.RangePasses (entryAt batch6_56) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry48 : Hyper.RangePasses (entryAt batch6_56) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry54 : Hyper.RangePasses (entryAt batch6_56) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry60 : Hyper.RangePasses (entryAt batch6_56) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry66 : Hyper.RangePasses (entryAt batch6_56) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry72 : Hyper.RangePasses (entryAt batch6_56) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry78 : Hyper.RangePasses (entryAt batch6_56) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry84 : Hyper.RangePasses (entryAt batch6_56) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry90 : Hyper.RangePasses (entryAt batch6_56) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry96 : Hyper.RangePasses (entryAt batch6_56) 96 102 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry102 : Hyper.RangePasses (entryAt batch6_56) 102 108 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry108 : Hyper.RangePasses (entryAt batch6_56) 108 114 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry114 : Hyper.RangePasses (entryAt batch6_56) 114 120 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry120 : Hyper.RangePasses (entryAt batch6_56) 120 126 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry126 : Hyper.RangePasses (entryAt batch6_56) 126 132 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry132 : Hyper.RangePasses (entryAt batch6_56) 132 138 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry138 : Hyper.RangePasses (entryAt batch6_56) 138 144 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry144 : Hyper.RangePasses (entryAt batch6_56) 144 150 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry150 : Hyper.RangePasses (entryAt batch6_56) 150 156 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry156 : Hyper.RangePasses (entryAt batch6_56) 156 162 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry162 : Hyper.RangePasses (entryAt batch6_56) 162 168 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry168 : Hyper.RangePasses (entryAt batch6_56) 168 174 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry174 : Hyper.RangePasses (entryAt batch6_56) 174 180 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry180 : Hyper.RangePasses (entryAt batch6_56) 180 186 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry186 : Hyper.RangePasses (entryAt batch6_56) 186 192 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry192 : Hyper.RangePasses (entryAt batch6_56) 192 198 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry198 : Hyper.RangePasses (entryAt batch6_56) 198 204 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry204 : Hyper.RangePasses (entryAt batch6_56) 204 210 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry210 : Hyper.RangePasses (entryAt batch6_56) 210 216 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry216 : Hyper.RangePasses (entryAt batch6_56) 216 222 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry222 : Hyper.RangePasses (entryAt batch6_56) 222 228 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry228 : Hyper.RangePasses (entryAt batch6_56) 228 234 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry234 : Hyper.RangePasses (entryAt batch6_56) 234 240 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry240 : Hyper.RangePasses (entryAt batch6_56) 240 244 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem tests : PackedSupport.Tested TenMoves.tenMoves PackedSix.codes Five.pool root6_56 words6_56 :=
  ⟨(Hyper.join_ranges (mid := 30) singles0 (Hyper.join_ranges (mid := 60) singles30 singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) pairs0 pairs5) (Hyper.join_ranges (mid := 15) pairs10 pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) pairs20 pairs25) (Hyper.join_ranges (mid := 35) pairs30 pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) pairs40 pairs45) (Hyper.join_ranges (mid := 55) pairs50 pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) pairs60 pairs65) (Hyper.join_ranges (mid := 75) pairs70 (Hyper.join_ranges (mid := 80) pairs75 pairs80))))),cuts0⟩

private theorem matrix : Hyper.Fast.coherent root6_56.anchor Five.pool.size = true := by decide +kernel
private theorem baseOK : root6_56.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done6_56 (positive : ∀ q ∈ Six.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch6_56 := by_packed TenMoves.tenMoves_valid PackedSix.codes_eq PackedSix.bounded_db
  tests matrix baseOK (Hyper.join_ranges (mid := 120) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) entry0 entry6) (Hyper.join_ranges (mid := 18) entry12 (Hyper.join_ranges (mid := 24) entry18 entry24))) (Hyper.join_ranges (mid := 42) (Hyper.join_ranges (mid := 36) entry30 entry36) (Hyper.join_ranges (mid := 48) entry42 (Hyper.join_ranges (mid := 54) entry48 entry54)))) (Hyper.join_ranges (mid := 90) (Hyper.join_ranges (mid := 72) (Hyper.join_ranges (mid := 66) entry60 entry66) (Hyper.join_ranges (mid := 78) entry72 (Hyper.join_ranges (mid := 84) entry78 entry84))) (Hyper.join_ranges (mid := 102) (Hyper.join_ranges (mid := 96) entry90 entry96) (Hyper.join_ranges (mid := 108) entry102 (Hyper.join_ranges (mid := 114) entry108 entry114))))) (Hyper.join_ranges (mid := 180) (Hyper.join_ranges (mid := 150) (Hyper.join_ranges (mid := 132) (Hyper.join_ranges (mid := 126) entry120 entry126) (Hyper.join_ranges (mid := 138) entry132 (Hyper.join_ranges (mid := 144) entry138 entry144))) (Hyper.join_ranges (mid := 162) (Hyper.join_ranges (mid := 156) entry150 entry156) (Hyper.join_ranges (mid := 168) entry162 (Hyper.join_ranges (mid := 174) entry168 entry174)))) (Hyper.join_ranges (mid := 210) (Hyper.join_ranges (mid := 192) (Hyper.join_ranges (mid := 186) entry180 entry186) (Hyper.join_ranges (mid := 198) entry192 (Hyper.join_ranges (mid := 204) entry198 entry204))) (Hyper.join_ranges (mid := 228) (Hyper.join_ranges (mid := 216) entry210 (Hyper.join_ranges (mid := 222) entry216 entry222)) (Hyper.join_ranges (mid := 234) entry228 (Hyper.join_ranges (mid := 240) entry234 entry240)))))) positive

#print axioms done6_56
end ThreeProblems.FCSearch.PairedRows
