import FCSearch.PairRows0
import FCSearch.PairSubject
import FCSearch.TenMoves
import FCSearch.PackedSix

namespace ThreeProblems.FCSearch.PairedRows
open ThreeProblems.FCDual ThreeProblems.FCSearch.PairSubject
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem r6_22_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 65 130 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts130 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 130 195 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts195 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 195 260 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts260 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 260 325 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts325 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 325 390 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts390 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 390 455 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts455 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 455 520 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts520 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 520 585 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts585 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 585 650 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts650 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 650 715 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts715 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 715 780 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts780 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 780 845 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts845 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 845 910 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts910 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 910 975 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts975 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 975 1040 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_cuts1040 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22) 1040 1045 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry0 : Hyper.RangePasses (entryAt batch6_22) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry6 : Hyper.RangePasses (entryAt batch6_22) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry12 : Hyper.RangePasses (entryAt batch6_22) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry18 : Hyper.RangePasses (entryAt batch6_22) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry24 : Hyper.RangePasses (entryAt batch6_22) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry30 : Hyper.RangePasses (entryAt batch6_22) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry36 : Hyper.RangePasses (entryAt batch6_22) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry42 : Hyper.RangePasses (entryAt batch6_22) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry48 : Hyper.RangePasses (entryAt batch6_22) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry54 : Hyper.RangePasses (entryAt batch6_22) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry60 : Hyper.RangePasses (entryAt batch6_22) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry66 : Hyper.RangePasses (entryAt batch6_22) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry72 : Hyper.RangePasses (entryAt batch6_22) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry78 : Hyper.RangePasses (entryAt batch6_22) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry84 : Hyper.RangePasses (entryAt batch6_22) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry90 : Hyper.RangePasses (entryAt batch6_22) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry96 : Hyper.RangePasses (entryAt batch6_22) 96 102 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry102 : Hyper.RangePasses (entryAt batch6_22) 102 108 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry108 : Hyper.RangePasses (entryAt batch6_22) 108 114 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry114 : Hyper.RangePasses (entryAt batch6_22) 114 120 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry120 : Hyper.RangePasses (entryAt batch6_22) 120 126 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry126 : Hyper.RangePasses (entryAt batch6_22) 126 132 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry132 : Hyper.RangePasses (entryAt batch6_22) 132 138 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry138 : Hyper.RangePasses (entryAt batch6_22) 138 144 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry144 : Hyper.RangePasses (entryAt batch6_22) 144 150 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry150 : Hyper.RangePasses (entryAt batch6_22) 150 156 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry156 : Hyper.RangePasses (entryAt batch6_22) 156 162 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry162 : Hyper.RangePasses (entryAt batch6_22) 162 168 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry168 : Hyper.RangePasses (entryAt batch6_22) 168 174 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry174 : Hyper.RangePasses (entryAt batch6_22) 174 180 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry180 : Hyper.RangePasses (entryAt batch6_22) 180 186 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry186 : Hyper.RangePasses (entryAt batch6_22) 186 192 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry192 : Hyper.RangePasses (entryAt batch6_22) 192 198 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry198 : Hyper.RangePasses (entryAt batch6_22) 198 204 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry204 : Hyper.RangePasses (entryAt batch6_22) 204 210 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry210 : Hyper.RangePasses (entryAt batch6_22) 210 216 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry216 : Hyper.RangePasses (entryAt batch6_22) 216 222 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry222 : Hyper.RangePasses (entryAt batch6_22) 222 228 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry228 : Hyper.RangePasses (entryAt batch6_22) 228 234 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry234 : Hyper.RangePasses (entryAt batch6_22) 234 240 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry240 : Hyper.RangePasses (entryAt batch6_22) 240 246 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry246 : Hyper.RangePasses (entryAt batch6_22) 246 252 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry252 : Hyper.RangePasses (entryAt batch6_22) 252 258 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry258 : Hyper.RangePasses (entryAt batch6_22) 258 264 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry264 : Hyper.RangePasses (entryAt batch6_22) 264 270 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry270 : Hyper.RangePasses (entryAt batch6_22) 270 276 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry276 : Hyper.RangePasses (entryAt batch6_22) 276 282 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry282 : Hyper.RangePasses (entryAt batch6_22) 282 288 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry288 : Hyper.RangePasses (entryAt batch6_22) 288 294 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry294 : Hyper.RangePasses (entryAt batch6_22) 294 300 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry300 : Hyper.RangePasses (entryAt batch6_22) 300 306 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry306 : Hyper.RangePasses (entryAt batch6_22) 306 312 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry312 : Hyper.RangePasses (entryAt batch6_22) 312 318 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry318 : Hyper.RangePasses (entryAt batch6_22) 318 324 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry324 : Hyper.RangePasses (entryAt batch6_22) 324 330 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry330 : Hyper.RangePasses (entryAt batch6_22) 330 336 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry336 : Hyper.RangePasses (entryAt batch6_22) 336 342 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry342 : Hyper.RangePasses (entryAt batch6_22) 342 348 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry348 : Hyper.RangePasses (entryAt batch6_22) 348 354 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry354 : Hyper.RangePasses (entryAt batch6_22) 354 360 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry360 : Hyper.RangePasses (entryAt batch6_22) 360 366 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_entry366 : Hyper.RangePasses (entryAt batch6_22) 366 368 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_22_tests : PackedSupport.Tested TenMoves.tenMoves PackedSix.codes Five.pool root6_22 words6_22 :=
  ⟨(Hyper.join_ranges (mid := 30) r6_22_singles0 (Hyper.join_ranges (mid := 60) r6_22_singles30 r6_22_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r6_22_pairs0 r6_22_pairs5) (Hyper.join_ranges (mid := 15) r6_22_pairs10 r6_22_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r6_22_pairs20 r6_22_pairs25) (Hyper.join_ranges (mid := 35) r6_22_pairs30 r6_22_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r6_22_pairs40 r6_22_pairs45) (Hyper.join_ranges (mid := 55) r6_22_pairs50 r6_22_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r6_22_pairs60 r6_22_pairs65) (Hyper.join_ranges (mid := 75) r6_22_pairs70 (Hyper.join_ranges (mid := 80) r6_22_pairs75 r6_22_pairs80))))),(Hyper.join_ranges (mid := 520) (Hyper.join_ranges (mid := 260) (Hyper.join_ranges (mid := 130) (Hyper.join_ranges (mid := 65) r6_22_cuts0 r6_22_cuts65) (Hyper.join_ranges (mid := 195) r6_22_cuts130 r6_22_cuts195)) (Hyper.join_ranges (mid := 390) (Hyper.join_ranges (mid := 325) r6_22_cuts260 r6_22_cuts325) (Hyper.join_ranges (mid := 455) r6_22_cuts390 r6_22_cuts455))) (Hyper.join_ranges (mid := 780) (Hyper.join_ranges (mid := 650) (Hyper.join_ranges (mid := 585) r6_22_cuts520 r6_22_cuts585) (Hyper.join_ranges (mid := 715) r6_22_cuts650 r6_22_cuts715)) (Hyper.join_ranges (mid := 910) (Hyper.join_ranges (mid := 845) r6_22_cuts780 r6_22_cuts845) (Hyper.join_ranges (mid := 975) r6_22_cuts910 (Hyper.join_ranges (mid := 1040) r6_22_cuts975 r6_22_cuts1040)))))⟩

private theorem r6_22_matrix : Hyper.Fast.coherent root6_22.anchor Five.pool.size = true := by decide +kernel
private theorem r6_22_baseOK : root6_22.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done6_22 (positive : ∀ q ∈ Six.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch6_22 := by_packed TenMoves.tenMoves_valid PackedSix.codes_eq PackedSix.bounded_db
  r6_22_tests r6_22_matrix r6_22_baseOK (Hyper.join_ranges (mid := 186) (Hyper.join_ranges (mid := 90) (Hyper.join_ranges (mid := 42) (Hyper.join_ranges (mid := 18) (Hyper.join_ranges (mid := 6) r6_22_entry0 (Hyper.join_ranges (mid := 12) r6_22_entry6 r6_22_entry12)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 24) r6_22_entry18 r6_22_entry24) (Hyper.join_ranges (mid := 36) r6_22_entry30 r6_22_entry36))) (Hyper.join_ranges (mid := 66) (Hyper.join_ranges (mid := 54) (Hyper.join_ranges (mid := 48) r6_22_entry42 r6_22_entry48) (Hyper.join_ranges (mid := 60) r6_22_entry54 r6_22_entry60)) (Hyper.join_ranges (mid := 78) (Hyper.join_ranges (mid := 72) r6_22_entry66 r6_22_entry72) (Hyper.join_ranges (mid := 84) r6_22_entry78 r6_22_entry84)))) (Hyper.join_ranges (mid := 138) (Hyper.join_ranges (mid := 114) (Hyper.join_ranges (mid := 102) (Hyper.join_ranges (mid := 96) r6_22_entry90 r6_22_entry96) (Hyper.join_ranges (mid := 108) r6_22_entry102 r6_22_entry108)) (Hyper.join_ranges (mid := 126) (Hyper.join_ranges (mid := 120) r6_22_entry114 r6_22_entry120) (Hyper.join_ranges (mid := 132) r6_22_entry126 r6_22_entry132))) (Hyper.join_ranges (mid := 162) (Hyper.join_ranges (mid := 150) (Hyper.join_ranges (mid := 144) r6_22_entry138 r6_22_entry144) (Hyper.join_ranges (mid := 156) r6_22_entry150 r6_22_entry156)) (Hyper.join_ranges (mid := 174) (Hyper.join_ranges (mid := 168) r6_22_entry162 r6_22_entry168) (Hyper.join_ranges (mid := 180) r6_22_entry174 r6_22_entry180))))) (Hyper.join_ranges (mid := 276) (Hyper.join_ranges (mid := 228) (Hyper.join_ranges (mid := 204) (Hyper.join_ranges (mid := 192) r6_22_entry186 (Hyper.join_ranges (mid := 198) r6_22_entry192 r6_22_entry198)) (Hyper.join_ranges (mid := 216) (Hyper.join_ranges (mid := 210) r6_22_entry204 r6_22_entry210) (Hyper.join_ranges (mid := 222) r6_22_entry216 r6_22_entry222))) (Hyper.join_ranges (mid := 252) (Hyper.join_ranges (mid := 240) (Hyper.join_ranges (mid := 234) r6_22_entry228 r6_22_entry234) (Hyper.join_ranges (mid := 246) r6_22_entry240 r6_22_entry246)) (Hyper.join_ranges (mid := 264) (Hyper.join_ranges (mid := 258) r6_22_entry252 r6_22_entry258) (Hyper.join_ranges (mid := 270) r6_22_entry264 r6_22_entry270)))) (Hyper.join_ranges (mid := 324) (Hyper.join_ranges (mid := 300) (Hyper.join_ranges (mid := 288) (Hyper.join_ranges (mid := 282) r6_22_entry276 r6_22_entry282) (Hyper.join_ranges (mid := 294) r6_22_entry288 r6_22_entry294)) (Hyper.join_ranges (mid := 312) (Hyper.join_ranges (mid := 306) r6_22_entry300 r6_22_entry306) (Hyper.join_ranges (mid := 318) r6_22_entry312 r6_22_entry318))) (Hyper.join_ranges (mid := 348) (Hyper.join_ranges (mid := 336) (Hyper.join_ranges (mid := 330) r6_22_entry324 r6_22_entry330) (Hyper.join_ranges (mid := 342) r6_22_entry336 r6_22_entry342)) (Hyper.join_ranges (mid := 360) (Hyper.join_ranges (mid := 354) r6_22_entry348 r6_22_entry354) (Hyper.join_ranges (mid := 366) r6_22_entry360 r6_22_entry366)))))) positive

#print axioms done6_22

private theorem r6_187_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187) 0 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry0 : Hyper.RangePasses (entryAt batch6_187) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry6 : Hyper.RangePasses (entryAt batch6_187) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry12 : Hyper.RangePasses (entryAt batch6_187) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry18 : Hyper.RangePasses (entryAt batch6_187) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry24 : Hyper.RangePasses (entryAt batch6_187) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry30 : Hyper.RangePasses (entryAt batch6_187) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry36 : Hyper.RangePasses (entryAt batch6_187) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry42 : Hyper.RangePasses (entryAt batch6_187) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry48 : Hyper.RangePasses (entryAt batch6_187) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry54 : Hyper.RangePasses (entryAt batch6_187) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry60 : Hyper.RangePasses (entryAt batch6_187) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry66 : Hyper.RangePasses (entryAt batch6_187) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry72 : Hyper.RangePasses (entryAt batch6_187) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry78 : Hyper.RangePasses (entryAt batch6_187) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry84 : Hyper.RangePasses (entryAt batch6_187) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry90 : Hyper.RangePasses (entryAt batch6_187) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry96 : Hyper.RangePasses (entryAt batch6_187) 96 102 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry102 : Hyper.RangePasses (entryAt batch6_187) 102 108 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry108 : Hyper.RangePasses (entryAt batch6_187) 108 114 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry114 : Hyper.RangePasses (entryAt batch6_187) 114 120 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry120 : Hyper.RangePasses (entryAt batch6_187) 120 126 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry126 : Hyper.RangePasses (entryAt batch6_187) 126 132 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry132 : Hyper.RangePasses (entryAt batch6_187) 132 138 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry138 : Hyper.RangePasses (entryAt batch6_187) 138 144 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry144 : Hyper.RangePasses (entryAt batch6_187) 144 150 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry150 : Hyper.RangePasses (entryAt batch6_187) 150 156 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry156 : Hyper.RangePasses (entryAt batch6_187) 156 162 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry162 : Hyper.RangePasses (entryAt batch6_187) 162 168 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry168 : Hyper.RangePasses (entryAt batch6_187) 168 174 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry174 : Hyper.RangePasses (entryAt batch6_187) 174 180 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry180 : Hyper.RangePasses (entryAt batch6_187) 180 186 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry186 : Hyper.RangePasses (entryAt batch6_187) 186 192 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_entry192 : Hyper.RangePasses (entryAt batch6_187) 192 196 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_187_tests : PackedSupport.Tested TenMoves.tenMoves PackedSix.codes Five.pool root6_187 words6_187 :=
  ⟨(Hyper.join_ranges (mid := 30) r6_187_singles0 (Hyper.join_ranges (mid := 60) r6_187_singles30 r6_187_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r6_187_pairs0 r6_187_pairs5) (Hyper.join_ranges (mid := 15) r6_187_pairs10 r6_187_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r6_187_pairs20 r6_187_pairs25) (Hyper.join_ranges (mid := 35) r6_187_pairs30 r6_187_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r6_187_pairs40 r6_187_pairs45) (Hyper.join_ranges (mid := 55) r6_187_pairs50 r6_187_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r6_187_pairs60 r6_187_pairs65) (Hyper.join_ranges (mid := 75) r6_187_pairs70 (Hyper.join_ranges (mid := 80) r6_187_pairs75 r6_187_pairs80))))),r6_187_cuts0⟩

private theorem r6_187_matrix : Hyper.Fast.coherent root6_187.anchor Five.pool.size = true := by decide +kernel
private theorem r6_187_baseOK : root6_187.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done6_187 (positive : ∀ q ∈ Six.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch6_187 := by_packed TenMoves.tenMoves_valid PackedSix.codes_eq PackedSix.bounded_db
  r6_187_tests r6_187_matrix r6_187_baseOK (Hyper.join_ranges (mid := 96) (Hyper.join_ranges (mid := 48) (Hyper.join_ranges (mid := 24) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r6_187_entry0 r6_187_entry6) (Hyper.join_ranges (mid := 18) r6_187_entry12 r6_187_entry18)) (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 30) r6_187_entry24 r6_187_entry30) (Hyper.join_ranges (mid := 42) r6_187_entry36 r6_187_entry42))) (Hyper.join_ranges (mid := 72) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 54) r6_187_entry48 r6_187_entry54) (Hyper.join_ranges (mid := 66) r6_187_entry60 r6_187_entry66)) (Hyper.join_ranges (mid := 84) (Hyper.join_ranges (mid := 78) r6_187_entry72 r6_187_entry78) (Hyper.join_ranges (mid := 90) r6_187_entry84 r6_187_entry90)))) (Hyper.join_ranges (mid := 144) (Hyper.join_ranges (mid := 120) (Hyper.join_ranges (mid := 108) (Hyper.join_ranges (mid := 102) r6_187_entry96 r6_187_entry102) (Hyper.join_ranges (mid := 114) r6_187_entry108 r6_187_entry114)) (Hyper.join_ranges (mid := 132) (Hyper.join_ranges (mid := 126) r6_187_entry120 r6_187_entry126) (Hyper.join_ranges (mid := 138) r6_187_entry132 r6_187_entry138))) (Hyper.join_ranges (mid := 168) (Hyper.join_ranges (mid := 156) (Hyper.join_ranges (mid := 150) r6_187_entry144 r6_187_entry150) (Hyper.join_ranges (mid := 162) r6_187_entry156 r6_187_entry162)) (Hyper.join_ranges (mid := 180) (Hyper.join_ranges (mid := 174) r6_187_entry168 r6_187_entry174) (Hyper.join_ranges (mid := 186) r6_187_entry180 (Hyper.join_ranges (mid := 192) r6_187_entry186 r6_187_entry192)))))) positive

#print axioms done6_187

private theorem r6_215_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 65 130 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_cuts130 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215) 130 173 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry0 : Hyper.RangePasses (entryAt batch6_215) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry6 : Hyper.RangePasses (entryAt batch6_215) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry12 : Hyper.RangePasses (entryAt batch6_215) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry18 : Hyper.RangePasses (entryAt batch6_215) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry24 : Hyper.RangePasses (entryAt batch6_215) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry30 : Hyper.RangePasses (entryAt batch6_215) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry36 : Hyper.RangePasses (entryAt batch6_215) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry42 : Hyper.RangePasses (entryAt batch6_215) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry48 : Hyper.RangePasses (entryAt batch6_215) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry54 : Hyper.RangePasses (entryAt batch6_215) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry60 : Hyper.RangePasses (entryAt batch6_215) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry66 : Hyper.RangePasses (entryAt batch6_215) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry72 : Hyper.RangePasses (entryAt batch6_215) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry78 : Hyper.RangePasses (entryAt batch6_215) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry84 : Hyper.RangePasses (entryAt batch6_215) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry90 : Hyper.RangePasses (entryAt batch6_215) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry96 : Hyper.RangePasses (entryAt batch6_215) 96 102 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry102 : Hyper.RangePasses (entryAt batch6_215) 102 108 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry108 : Hyper.RangePasses (entryAt batch6_215) 108 114 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry114 : Hyper.RangePasses (entryAt batch6_215) 114 120 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry120 : Hyper.RangePasses (entryAt batch6_215) 120 126 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry126 : Hyper.RangePasses (entryAt batch6_215) 126 132 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry132 : Hyper.RangePasses (entryAt batch6_215) 132 138 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry138 : Hyper.RangePasses (entryAt batch6_215) 138 144 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry144 : Hyper.RangePasses (entryAt batch6_215) 144 150 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry150 : Hyper.RangePasses (entryAt batch6_215) 150 156 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry156 : Hyper.RangePasses (entryAt batch6_215) 156 162 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry162 : Hyper.RangePasses (entryAt batch6_215) 162 168 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry168 : Hyper.RangePasses (entryAt batch6_215) 168 174 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry174 : Hyper.RangePasses (entryAt batch6_215) 174 180 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry180 : Hyper.RangePasses (entryAt batch6_215) 180 186 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry186 : Hyper.RangePasses (entryAt batch6_215) 186 192 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry192 : Hyper.RangePasses (entryAt batch6_215) 192 198 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry198 : Hyper.RangePasses (entryAt batch6_215) 198 204 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_entry204 : Hyper.RangePasses (entryAt batch6_215) 204 207 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r6_215_tests : PackedSupport.Tested TenMoves.tenMoves PackedSix.codes Five.pool root6_215 words6_215 :=
  ⟨(Hyper.join_ranges (mid := 30) r6_215_singles0 (Hyper.join_ranges (mid := 60) r6_215_singles30 r6_215_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r6_215_pairs0 r6_215_pairs5) (Hyper.join_ranges (mid := 15) r6_215_pairs10 r6_215_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r6_215_pairs20 r6_215_pairs25) (Hyper.join_ranges (mid := 35) r6_215_pairs30 r6_215_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r6_215_pairs40 r6_215_pairs45) (Hyper.join_ranges (mid := 55) r6_215_pairs50 r6_215_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r6_215_pairs60 r6_215_pairs65) (Hyper.join_ranges (mid := 75) r6_215_pairs70 (Hyper.join_ranges (mid := 80) r6_215_pairs75 r6_215_pairs80))))),(Hyper.join_ranges (mid := 65) r6_215_cuts0 (Hyper.join_ranges (mid := 130) r6_215_cuts65 r6_215_cuts130))⟩

private theorem r6_215_matrix : Hyper.Fast.coherent root6_215.anchor Five.pool.size = true := by decide +kernel
private theorem r6_215_baseOK : root6_215.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done6_215 (positive : ∀ q ∈ Six.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch6_215 := by_packed TenMoves.tenMoves_valid PackedSix.codes_eq PackedSix.bounded_db
  r6_215_tests r6_215_matrix r6_215_baseOK (Hyper.join_ranges (mid := 102) (Hyper.join_ranges (mid := 48) (Hyper.join_ranges (mid := 24) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r6_215_entry0 r6_215_entry6) (Hyper.join_ranges (mid := 18) r6_215_entry12 r6_215_entry18)) (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 30) r6_215_entry24 r6_215_entry30) (Hyper.join_ranges (mid := 42) r6_215_entry36 r6_215_entry42))) (Hyper.join_ranges (mid := 72) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 54) r6_215_entry48 r6_215_entry54) (Hyper.join_ranges (mid := 66) r6_215_entry60 r6_215_entry66)) (Hyper.join_ranges (mid := 84) (Hyper.join_ranges (mid := 78) r6_215_entry72 r6_215_entry78) (Hyper.join_ranges (mid := 90) r6_215_entry84 (Hyper.join_ranges (mid := 96) r6_215_entry90 r6_215_entry96))))) (Hyper.join_ranges (mid := 156) (Hyper.join_ranges (mid := 126) (Hyper.join_ranges (mid := 114) (Hyper.join_ranges (mid := 108) r6_215_entry102 r6_215_entry108) (Hyper.join_ranges (mid := 120) r6_215_entry114 r6_215_entry120)) (Hyper.join_ranges (mid := 138) (Hyper.join_ranges (mid := 132) r6_215_entry126 r6_215_entry132) (Hyper.join_ranges (mid := 144) r6_215_entry138 (Hyper.join_ranges (mid := 150) r6_215_entry144 r6_215_entry150)))) (Hyper.join_ranges (mid := 180) (Hyper.join_ranges (mid := 168) (Hyper.join_ranges (mid := 162) r6_215_entry156 r6_215_entry162) (Hyper.join_ranges (mid := 174) r6_215_entry168 r6_215_entry174)) (Hyper.join_ranges (mid := 192) (Hyper.join_ranges (mid := 186) r6_215_entry180 r6_215_entry186) (Hyper.join_ranges (mid := 198) r6_215_entry192 (Hyper.join_ranges (mid := 204) r6_215_entry198 r6_215_entry204)))))) positive

#print axioms done6_215
end ThreeProblems.FCSearch.PairedRows
