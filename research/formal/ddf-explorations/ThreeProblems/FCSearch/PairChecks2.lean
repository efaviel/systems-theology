import FCSearch.PairRows2
import FCSearch.PairSubject
import FCSearch.TenMoves
import FCSearch.PackedSeven

namespace ThreeProblems.FCSearch.PairedRows
open ThreeProblems.FCDual ThreeProblems.FCSearch.PairSubject
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem r7_1283_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283) 65 119 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry0 : Hyper.RangePasses (entryAt batch7_1283) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry6 : Hyper.RangePasses (entryAt batch7_1283) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry12 : Hyper.RangePasses (entryAt batch7_1283) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry18 : Hyper.RangePasses (entryAt batch7_1283) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry24 : Hyper.RangePasses (entryAt batch7_1283) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry30 : Hyper.RangePasses (entryAt batch7_1283) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry36 : Hyper.RangePasses (entryAt batch7_1283) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry42 : Hyper.RangePasses (entryAt batch7_1283) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry48 : Hyper.RangePasses (entryAt batch7_1283) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry54 : Hyper.RangePasses (entryAt batch7_1283) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry60 : Hyper.RangePasses (entryAt batch7_1283) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry66 : Hyper.RangePasses (entryAt batch7_1283) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry72 : Hyper.RangePasses (entryAt batch7_1283) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry78 : Hyper.RangePasses (entryAt batch7_1283) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry84 : Hyper.RangePasses (entryAt batch7_1283) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry90 : Hyper.RangePasses (entryAt batch7_1283) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry96 : Hyper.RangePasses (entryAt batch7_1283) 96 102 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry102 : Hyper.RangePasses (entryAt batch7_1283) 102 108 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry108 : Hyper.RangePasses (entryAt batch7_1283) 108 114 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry114 : Hyper.RangePasses (entryAt batch7_1283) 114 120 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry120 : Hyper.RangePasses (entryAt batch7_1283) 120 126 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_entry126 : Hyper.RangePasses (entryAt batch7_1283) 126 132 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1283_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_1283 words7_1283 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_1283_singles0 (Hyper.join_ranges (mid := 60) r7_1283_singles30 r7_1283_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_1283_pairs0 r7_1283_pairs5) (Hyper.join_ranges (mid := 15) r7_1283_pairs10 r7_1283_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_1283_pairs20 r7_1283_pairs25) (Hyper.join_ranges (mid := 35) r7_1283_pairs30 r7_1283_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_1283_pairs40 r7_1283_pairs45) (Hyper.join_ranges (mid := 55) r7_1283_pairs50 r7_1283_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_1283_pairs60 r7_1283_pairs65) (Hyper.join_ranges (mid := 75) r7_1283_pairs70 (Hyper.join_ranges (mid := 80) r7_1283_pairs75 r7_1283_pairs80))))),(Hyper.join_ranges (mid := 65) r7_1283_cuts0 r7_1283_cuts65)⟩

private theorem r7_1283_matrix : Hyper.Fast.coherent root7_1283.anchor Five.pool.size = true := by decide +kernel
private theorem r7_1283_baseOK : root7_1283.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_1283 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_1283 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_1283_tests r7_1283_matrix r7_1283_baseOK (Hyper.join_ranges (mid := 66) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r7_1283_entry0 r7_1283_entry6) (Hyper.join_ranges (mid := 18) r7_1283_entry12 (Hyper.join_ranges (mid := 24) r7_1283_entry18 r7_1283_entry24))) (Hyper.join_ranges (mid := 48) (Hyper.join_ranges (mid := 36) r7_1283_entry30 (Hyper.join_ranges (mid := 42) r7_1283_entry36 r7_1283_entry42)) (Hyper.join_ranges (mid := 54) r7_1283_entry48 (Hyper.join_ranges (mid := 60) r7_1283_entry54 r7_1283_entry60)))) (Hyper.join_ranges (mid := 96) (Hyper.join_ranges (mid := 78) (Hyper.join_ranges (mid := 72) r7_1283_entry66 r7_1283_entry72) (Hyper.join_ranges (mid := 84) r7_1283_entry78 (Hyper.join_ranges (mid := 90) r7_1283_entry84 r7_1283_entry90))) (Hyper.join_ranges (mid := 114) (Hyper.join_ranges (mid := 102) r7_1283_entry96 (Hyper.join_ranges (mid := 108) r7_1283_entry102 r7_1283_entry108)) (Hyper.join_ranges (mid := 120) r7_1283_entry114 (Hyper.join_ranges (mid := 126) r7_1283_entry120 r7_1283_entry126))))) positive

#print axioms done7_1283

private theorem r7_1284_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 65 130 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts130 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 130 195 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts195 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 195 260 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts260 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 260 325 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts325 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 325 390 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts390 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 390 455 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts455 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 455 520 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts520 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 520 585 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts585 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 585 650 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts650 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 650 715 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts715 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 715 780 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_cuts780 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284) 780 784 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry0 : Hyper.RangePasses (entryAt batch7_1284) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry6 : Hyper.RangePasses (entryAt batch7_1284) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry12 : Hyper.RangePasses (entryAt batch7_1284) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry18 : Hyper.RangePasses (entryAt batch7_1284) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry24 : Hyper.RangePasses (entryAt batch7_1284) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry30 : Hyper.RangePasses (entryAt batch7_1284) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry36 : Hyper.RangePasses (entryAt batch7_1284) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry42 : Hyper.RangePasses (entryAt batch7_1284) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry48 : Hyper.RangePasses (entryAt batch7_1284) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry54 : Hyper.RangePasses (entryAt batch7_1284) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry60 : Hyper.RangePasses (entryAt batch7_1284) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry66 : Hyper.RangePasses (entryAt batch7_1284) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry72 : Hyper.RangePasses (entryAt batch7_1284) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry78 : Hyper.RangePasses (entryAt batch7_1284) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry84 : Hyper.RangePasses (entryAt batch7_1284) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry90 : Hyper.RangePasses (entryAt batch7_1284) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry96 : Hyper.RangePasses (entryAt batch7_1284) 96 102 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry102 : Hyper.RangePasses (entryAt batch7_1284) 102 108 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry108 : Hyper.RangePasses (entryAt batch7_1284) 108 114 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry114 : Hyper.RangePasses (entryAt batch7_1284) 114 120 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry120 : Hyper.RangePasses (entryAt batch7_1284) 120 126 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry126 : Hyper.RangePasses (entryAt batch7_1284) 126 132 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry132 : Hyper.RangePasses (entryAt batch7_1284) 132 138 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry138 : Hyper.RangePasses (entryAt batch7_1284) 138 144 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry144 : Hyper.RangePasses (entryAt batch7_1284) 144 150 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_entry150 : Hyper.RangePasses (entryAt batch7_1284) 150 152 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1284_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_1284 words7_1284 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_1284_singles0 (Hyper.join_ranges (mid := 60) r7_1284_singles30 r7_1284_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_1284_pairs0 r7_1284_pairs5) (Hyper.join_ranges (mid := 15) r7_1284_pairs10 r7_1284_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_1284_pairs20 r7_1284_pairs25) (Hyper.join_ranges (mid := 35) r7_1284_pairs30 r7_1284_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_1284_pairs40 r7_1284_pairs45) (Hyper.join_ranges (mid := 55) r7_1284_pairs50 r7_1284_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_1284_pairs60 r7_1284_pairs65) (Hyper.join_ranges (mid := 75) r7_1284_pairs70 (Hyper.join_ranges (mid := 80) r7_1284_pairs75 r7_1284_pairs80))))),(Hyper.join_ranges (mid := 390) (Hyper.join_ranges (mid := 195) (Hyper.join_ranges (mid := 65) r7_1284_cuts0 (Hyper.join_ranges (mid := 130) r7_1284_cuts65 r7_1284_cuts130)) (Hyper.join_ranges (mid := 260) r7_1284_cuts195 (Hyper.join_ranges (mid := 325) r7_1284_cuts260 r7_1284_cuts325))) (Hyper.join_ranges (mid := 585) (Hyper.join_ranges (mid := 455) r7_1284_cuts390 (Hyper.join_ranges (mid := 520) r7_1284_cuts455 r7_1284_cuts520)) (Hyper.join_ranges (mid := 715) (Hyper.join_ranges (mid := 650) r7_1284_cuts585 r7_1284_cuts650) (Hyper.join_ranges (mid := 780) r7_1284_cuts715 r7_1284_cuts780))))⟩

private theorem r7_1284_matrix : Hyper.Fast.coherent root7_1284.anchor Five.pool.size = true := by decide +kernel
private theorem r7_1284_baseOK : root7_1284.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_1284 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_1284 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_1284_tests r7_1284_matrix r7_1284_baseOK (Hyper.join_ranges (mid := 78) (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 18) (Hyper.join_ranges (mid := 6) r7_1284_entry0 (Hyper.join_ranges (mid := 12) r7_1284_entry6 r7_1284_entry12)) (Hyper.join_ranges (mid := 24) r7_1284_entry18 (Hyper.join_ranges (mid := 30) r7_1284_entry24 r7_1284_entry30))) (Hyper.join_ranges (mid := 54) (Hyper.join_ranges (mid := 42) r7_1284_entry36 (Hyper.join_ranges (mid := 48) r7_1284_entry42 r7_1284_entry48)) (Hyper.join_ranges (mid := 66) (Hyper.join_ranges (mid := 60) r7_1284_entry54 r7_1284_entry60) (Hyper.join_ranges (mid := 72) r7_1284_entry66 r7_1284_entry72)))) (Hyper.join_ranges (mid := 114) (Hyper.join_ranges (mid := 96) (Hyper.join_ranges (mid := 84) r7_1284_entry78 (Hyper.join_ranges (mid := 90) r7_1284_entry84 r7_1284_entry90)) (Hyper.join_ranges (mid := 102) r7_1284_entry96 (Hyper.join_ranges (mid := 108) r7_1284_entry102 r7_1284_entry108))) (Hyper.join_ranges (mid := 132) (Hyper.join_ranges (mid := 120) r7_1284_entry114 (Hyper.join_ranges (mid := 126) r7_1284_entry120 r7_1284_entry126)) (Hyper.join_ranges (mid := 144) (Hyper.join_ranges (mid := 138) r7_1284_entry132 r7_1284_entry138) (Hyper.join_ranges (mid := 150) r7_1284_entry144 r7_1284_entry150))))) positive

#print axioms done7_1284

private theorem r7_1844_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 65 130 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts130 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 130 195 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts195 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 195 260 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts260 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 260 325 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts325 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 325 390 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts390 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 390 455 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts455 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 455 520 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts520 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 520 585 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts585 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 585 650 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts650 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 650 715 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts715 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 715 780 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_cuts780 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844) 780 793 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry0 : Hyper.RangePasses (entryAt batch7_1844) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry6 : Hyper.RangePasses (entryAt batch7_1844) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry12 : Hyper.RangePasses (entryAt batch7_1844) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry18 : Hyper.RangePasses (entryAt batch7_1844) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry24 : Hyper.RangePasses (entryAt batch7_1844) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry30 : Hyper.RangePasses (entryAt batch7_1844) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry36 : Hyper.RangePasses (entryAt batch7_1844) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry42 : Hyper.RangePasses (entryAt batch7_1844) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry48 : Hyper.RangePasses (entryAt batch7_1844) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry54 : Hyper.RangePasses (entryAt batch7_1844) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry60 : Hyper.RangePasses (entryAt batch7_1844) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry66 : Hyper.RangePasses (entryAt batch7_1844) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry72 : Hyper.RangePasses (entryAt batch7_1844) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry78 : Hyper.RangePasses (entryAt batch7_1844) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry84 : Hyper.RangePasses (entryAt batch7_1844) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry90 : Hyper.RangePasses (entryAt batch7_1844) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_entry96 : Hyper.RangePasses (entryAt batch7_1844) 96 99 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1844_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_1844 words7_1844 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_1844_singles0 (Hyper.join_ranges (mid := 60) r7_1844_singles30 r7_1844_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_1844_pairs0 r7_1844_pairs5) (Hyper.join_ranges (mid := 15) r7_1844_pairs10 r7_1844_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_1844_pairs20 r7_1844_pairs25) (Hyper.join_ranges (mid := 35) r7_1844_pairs30 r7_1844_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_1844_pairs40 r7_1844_pairs45) (Hyper.join_ranges (mid := 55) r7_1844_pairs50 r7_1844_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_1844_pairs60 r7_1844_pairs65) (Hyper.join_ranges (mid := 75) r7_1844_pairs70 (Hyper.join_ranges (mid := 80) r7_1844_pairs75 r7_1844_pairs80))))),(Hyper.join_ranges (mid := 390) (Hyper.join_ranges (mid := 195) (Hyper.join_ranges (mid := 65) r7_1844_cuts0 (Hyper.join_ranges (mid := 130) r7_1844_cuts65 r7_1844_cuts130)) (Hyper.join_ranges (mid := 260) r7_1844_cuts195 (Hyper.join_ranges (mid := 325) r7_1844_cuts260 r7_1844_cuts325))) (Hyper.join_ranges (mid := 585) (Hyper.join_ranges (mid := 455) r7_1844_cuts390 (Hyper.join_ranges (mid := 520) r7_1844_cuts455 r7_1844_cuts520)) (Hyper.join_ranges (mid := 715) (Hyper.join_ranges (mid := 650) r7_1844_cuts585 r7_1844_cuts650) (Hyper.join_ranges (mid := 780) r7_1844_cuts715 r7_1844_cuts780))))⟩

private theorem r7_1844_matrix : Hyper.Fast.coherent root7_1844.anchor Five.pool.size = true := by decide +kernel
private theorem r7_1844_baseOK : root7_1844.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_1844 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_1844 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_1844_tests r7_1844_matrix r7_1844_baseOK (Hyper.join_ranges (mid := 48) (Hyper.join_ranges (mid := 24) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r7_1844_entry0 r7_1844_entry6) (Hyper.join_ranges (mid := 18) r7_1844_entry12 r7_1844_entry18)) (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 30) r7_1844_entry24 r7_1844_entry30) (Hyper.join_ranges (mid := 42) r7_1844_entry36 r7_1844_entry42))) (Hyper.join_ranges (mid := 72) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 54) r7_1844_entry48 r7_1844_entry54) (Hyper.join_ranges (mid := 66) r7_1844_entry60 r7_1844_entry66)) (Hyper.join_ranges (mid := 84) (Hyper.join_ranges (mid := 78) r7_1844_entry72 r7_1844_entry78) (Hyper.join_ranges (mid := 90) r7_1844_entry84 (Hyper.join_ranges (mid := 96) r7_1844_entry90 r7_1844_entry96))))) positive

#print axioms done7_1844

private theorem r7_2297_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 65 130 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_cuts130 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 130 195 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_cuts195 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297) 195 207 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry0 : Hyper.RangePasses (entryAt batch7_2297) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry6 : Hyper.RangePasses (entryAt batch7_2297) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry12 : Hyper.RangePasses (entryAt batch7_2297) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry18 : Hyper.RangePasses (entryAt batch7_2297) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry24 : Hyper.RangePasses (entryAt batch7_2297) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry30 : Hyper.RangePasses (entryAt batch7_2297) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry36 : Hyper.RangePasses (entryAt batch7_2297) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry42 : Hyper.RangePasses (entryAt batch7_2297) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry48 : Hyper.RangePasses (entryAt batch7_2297) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry54 : Hyper.RangePasses (entryAt batch7_2297) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry60 : Hyper.RangePasses (entryAt batch7_2297) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry66 : Hyper.RangePasses (entryAt batch7_2297) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry72 : Hyper.RangePasses (entryAt batch7_2297) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry78 : Hyper.RangePasses (entryAt batch7_2297) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry84 : Hyper.RangePasses (entryAt batch7_2297) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry90 : Hyper.RangePasses (entryAt batch7_2297) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry96 : Hyper.RangePasses (entryAt batch7_2297) 96 102 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry102 : Hyper.RangePasses (entryAt batch7_2297) 102 108 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry108 : Hyper.RangePasses (entryAt batch7_2297) 108 114 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry114 : Hyper.RangePasses (entryAt batch7_2297) 114 120 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry120 : Hyper.RangePasses (entryAt batch7_2297) 120 126 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry126 : Hyper.RangePasses (entryAt batch7_2297) 126 132 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_entry132 : Hyper.RangePasses (entryAt batch7_2297) 132 134 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2297_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_2297 words7_2297 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_2297_singles0 (Hyper.join_ranges (mid := 60) r7_2297_singles30 r7_2297_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_2297_pairs0 r7_2297_pairs5) (Hyper.join_ranges (mid := 15) r7_2297_pairs10 r7_2297_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_2297_pairs20 r7_2297_pairs25) (Hyper.join_ranges (mid := 35) r7_2297_pairs30 r7_2297_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_2297_pairs40 r7_2297_pairs45) (Hyper.join_ranges (mid := 55) r7_2297_pairs50 r7_2297_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_2297_pairs60 r7_2297_pairs65) (Hyper.join_ranges (mid := 75) r7_2297_pairs70 (Hyper.join_ranges (mid := 80) r7_2297_pairs75 r7_2297_pairs80))))),(Hyper.join_ranges (mid := 130) (Hyper.join_ranges (mid := 65) r7_2297_cuts0 r7_2297_cuts65) (Hyper.join_ranges (mid := 195) r7_2297_cuts130 r7_2297_cuts195))⟩

private theorem r7_2297_matrix : Hyper.Fast.coherent root7_2297.anchor Five.pool.size = true := by decide +kernel
private theorem r7_2297_baseOK : root7_2297.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_2297 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_2297 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_2297_tests r7_2297_matrix r7_2297_baseOK (Hyper.join_ranges (mid := 66) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r7_2297_entry0 r7_2297_entry6) (Hyper.join_ranges (mid := 18) r7_2297_entry12 (Hyper.join_ranges (mid := 24) r7_2297_entry18 r7_2297_entry24))) (Hyper.join_ranges (mid := 48) (Hyper.join_ranges (mid := 36) r7_2297_entry30 (Hyper.join_ranges (mid := 42) r7_2297_entry36 r7_2297_entry42)) (Hyper.join_ranges (mid := 54) r7_2297_entry48 (Hyper.join_ranges (mid := 60) r7_2297_entry54 r7_2297_entry60)))) (Hyper.join_ranges (mid := 102) (Hyper.join_ranges (mid := 84) (Hyper.join_ranges (mid := 72) r7_2297_entry66 (Hyper.join_ranges (mid := 78) r7_2297_entry72 r7_2297_entry78)) (Hyper.join_ranges (mid := 90) r7_2297_entry84 (Hyper.join_ranges (mid := 96) r7_2297_entry90 r7_2297_entry96))) (Hyper.join_ranges (mid := 120) (Hyper.join_ranges (mid := 108) r7_2297_entry102 (Hyper.join_ranges (mid := 114) r7_2297_entry108 r7_2297_entry114)) (Hyper.join_ranges (mid := 126) r7_2297_entry120 (Hyper.join_ranges (mid := 132) r7_2297_entry126 r7_2297_entry132))))) positive

#print axioms done7_2297
end ThreeProblems.FCSearch.PairedRows
