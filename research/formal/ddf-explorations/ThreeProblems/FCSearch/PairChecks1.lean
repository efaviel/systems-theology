import FCSearch.PairRows1
import FCSearch.PairSubject
import FCSearch.TenMoves
import FCSearch.PackedSeven

namespace ThreeProblems.FCSearch.PairedRows
open ThreeProblems.FCDual ThreeProblems.FCSearch.PairSubject
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem r7_918_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918) 0 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry0 : Hyper.RangePasses (entryAt batch7_918) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry6 : Hyper.RangePasses (entryAt batch7_918) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry12 : Hyper.RangePasses (entryAt batch7_918) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry18 : Hyper.RangePasses (entryAt batch7_918) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry24 : Hyper.RangePasses (entryAt batch7_918) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry30 : Hyper.RangePasses (entryAt batch7_918) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry36 : Hyper.RangePasses (entryAt batch7_918) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry42 : Hyper.RangePasses (entryAt batch7_918) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry48 : Hyper.RangePasses (entryAt batch7_918) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry54 : Hyper.RangePasses (entryAt batch7_918) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry60 : Hyper.RangePasses (entryAt batch7_918) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry66 : Hyper.RangePasses (entryAt batch7_918) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry72 : Hyper.RangePasses (entryAt batch7_918) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_entry78 : Hyper.RangePasses (entryAt batch7_918) 78 81 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_918_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_918 words7_918 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_918_singles0 (Hyper.join_ranges (mid := 60) r7_918_singles30 r7_918_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_918_pairs0 r7_918_pairs5) (Hyper.join_ranges (mid := 15) r7_918_pairs10 r7_918_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_918_pairs20 r7_918_pairs25) (Hyper.join_ranges (mid := 35) r7_918_pairs30 r7_918_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_918_pairs40 r7_918_pairs45) (Hyper.join_ranges (mid := 55) r7_918_pairs50 r7_918_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_918_pairs60 r7_918_pairs65) (Hyper.join_ranges (mid := 75) r7_918_pairs70 (Hyper.join_ranges (mid := 80) r7_918_pairs75 r7_918_pairs80))))),r7_918_cuts0⟩

private theorem r7_918_matrix : Hyper.Fast.coherent root7_918.anchor Five.pool.size = true := by decide +kernel
private theorem r7_918_baseOK : root7_918.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_918 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_918 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_918_tests r7_918_matrix r7_918_baseOK (Hyper.join_ranges (mid := 42) (Hyper.join_ranges (mid := 18) (Hyper.join_ranges (mid := 6) r7_918_entry0 (Hyper.join_ranges (mid := 12) r7_918_entry6 r7_918_entry12)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 24) r7_918_entry18 r7_918_entry24) (Hyper.join_ranges (mid := 36) r7_918_entry30 r7_918_entry36))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 48) r7_918_entry42 (Hyper.join_ranges (mid := 54) r7_918_entry48 r7_918_entry54)) (Hyper.join_ranges (mid := 72) (Hyper.join_ranges (mid := 66) r7_918_entry60 r7_918_entry66) (Hyper.join_ranges (mid := 78) r7_918_entry72 r7_918_entry78)))) positive

#print axioms done7_918

private theorem r7_1204_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 65 130 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_cuts130 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 130 195 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_cuts195 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 195 260 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_cuts260 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 260 325 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_cuts325 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 325 390 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_cuts390 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 390 455 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_cuts455 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 455 520 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_cuts520 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 520 585 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_cuts585 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 585 650 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_cuts650 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204) 650 705 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry0 : Hyper.RangePasses (entryAt batch7_1204) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry6 : Hyper.RangePasses (entryAt batch7_1204) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry12 : Hyper.RangePasses (entryAt batch7_1204) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry18 : Hyper.RangePasses (entryAt batch7_1204) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry24 : Hyper.RangePasses (entryAt batch7_1204) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry30 : Hyper.RangePasses (entryAt batch7_1204) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry36 : Hyper.RangePasses (entryAt batch7_1204) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry42 : Hyper.RangePasses (entryAt batch7_1204) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry48 : Hyper.RangePasses (entryAt batch7_1204) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry54 : Hyper.RangePasses (entryAt batch7_1204) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry60 : Hyper.RangePasses (entryAt batch7_1204) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry66 : Hyper.RangePasses (entryAt batch7_1204) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry72 : Hyper.RangePasses (entryAt batch7_1204) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry78 : Hyper.RangePasses (entryAt batch7_1204) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry84 : Hyper.RangePasses (entryAt batch7_1204) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry90 : Hyper.RangePasses (entryAt batch7_1204) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry96 : Hyper.RangePasses (entryAt batch7_1204) 96 102 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry102 : Hyper.RangePasses (entryAt batch7_1204) 102 108 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry108 : Hyper.RangePasses (entryAt batch7_1204) 108 114 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry114 : Hyper.RangePasses (entryAt batch7_1204) 114 120 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry120 : Hyper.RangePasses (entryAt batch7_1204) 120 126 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry126 : Hyper.RangePasses (entryAt batch7_1204) 126 132 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry132 : Hyper.RangePasses (entryAt batch7_1204) 132 138 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry138 : Hyper.RangePasses (entryAt batch7_1204) 138 144 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry144 : Hyper.RangePasses (entryAt batch7_1204) 144 150 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry150 : Hyper.RangePasses (entryAt batch7_1204) 150 156 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry156 : Hyper.RangePasses (entryAt batch7_1204) 156 162 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry162 : Hyper.RangePasses (entryAt batch7_1204) 162 168 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry168 : Hyper.RangePasses (entryAt batch7_1204) 168 174 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry174 : Hyper.RangePasses (entryAt batch7_1204) 174 180 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry180 : Hyper.RangePasses (entryAt batch7_1204) 180 186 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry186 : Hyper.RangePasses (entryAt batch7_1204) 186 192 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry192 : Hyper.RangePasses (entryAt batch7_1204) 192 198 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry198 : Hyper.RangePasses (entryAt batch7_1204) 198 204 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry204 : Hyper.RangePasses (entryAt batch7_1204) 204 210 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry210 : Hyper.RangePasses (entryAt batch7_1204) 210 216 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry216 : Hyper.RangePasses (entryAt batch7_1204) 216 222 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry222 : Hyper.RangePasses (entryAt batch7_1204) 222 228 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry228 : Hyper.RangePasses (entryAt batch7_1204) 228 234 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_entry234 : Hyper.RangePasses (entryAt batch7_1204) 234 239 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1204_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_1204 words7_1204 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_1204_singles0 (Hyper.join_ranges (mid := 60) r7_1204_singles30 r7_1204_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_1204_pairs0 r7_1204_pairs5) (Hyper.join_ranges (mid := 15) r7_1204_pairs10 r7_1204_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_1204_pairs20 r7_1204_pairs25) (Hyper.join_ranges (mid := 35) r7_1204_pairs30 r7_1204_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_1204_pairs40 r7_1204_pairs45) (Hyper.join_ranges (mid := 55) r7_1204_pairs50 r7_1204_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_1204_pairs60 r7_1204_pairs65) (Hyper.join_ranges (mid := 75) r7_1204_pairs70 (Hyper.join_ranges (mid := 80) r7_1204_pairs75 r7_1204_pairs80))))),(Hyper.join_ranges (mid := 325) (Hyper.join_ranges (mid := 130) (Hyper.join_ranges (mid := 65) r7_1204_cuts0 r7_1204_cuts65) (Hyper.join_ranges (mid := 195) r7_1204_cuts130 (Hyper.join_ranges (mid := 260) r7_1204_cuts195 r7_1204_cuts260))) (Hyper.join_ranges (mid := 520) (Hyper.join_ranges (mid := 390) r7_1204_cuts325 (Hyper.join_ranges (mid := 455) r7_1204_cuts390 r7_1204_cuts455)) (Hyper.join_ranges (mid := 585) r7_1204_cuts520 (Hyper.join_ranges (mid := 650) r7_1204_cuts585 r7_1204_cuts650))))⟩

private theorem r7_1204_matrix : Hyper.Fast.coherent root7_1204.anchor Five.pool.size = true := by decide +kernel
private theorem r7_1204_baseOK : root7_1204.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_1204 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_1204 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_1204_tests r7_1204_matrix r7_1204_baseOK (Hyper.join_ranges (mid := 120) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r7_1204_entry0 r7_1204_entry6) (Hyper.join_ranges (mid := 18) r7_1204_entry12 (Hyper.join_ranges (mid := 24) r7_1204_entry18 r7_1204_entry24))) (Hyper.join_ranges (mid := 42) (Hyper.join_ranges (mid := 36) r7_1204_entry30 r7_1204_entry36) (Hyper.join_ranges (mid := 48) r7_1204_entry42 (Hyper.join_ranges (mid := 54) r7_1204_entry48 r7_1204_entry54)))) (Hyper.join_ranges (mid := 90) (Hyper.join_ranges (mid := 72) (Hyper.join_ranges (mid := 66) r7_1204_entry60 r7_1204_entry66) (Hyper.join_ranges (mid := 78) r7_1204_entry72 (Hyper.join_ranges (mid := 84) r7_1204_entry78 r7_1204_entry84))) (Hyper.join_ranges (mid := 102) (Hyper.join_ranges (mid := 96) r7_1204_entry90 r7_1204_entry96) (Hyper.join_ranges (mid := 108) r7_1204_entry102 (Hyper.join_ranges (mid := 114) r7_1204_entry108 r7_1204_entry114))))) (Hyper.join_ranges (mid := 180) (Hyper.join_ranges (mid := 150) (Hyper.join_ranges (mid := 132) (Hyper.join_ranges (mid := 126) r7_1204_entry120 r7_1204_entry126) (Hyper.join_ranges (mid := 138) r7_1204_entry132 (Hyper.join_ranges (mid := 144) r7_1204_entry138 r7_1204_entry144))) (Hyper.join_ranges (mid := 162) (Hyper.join_ranges (mid := 156) r7_1204_entry150 r7_1204_entry156) (Hyper.join_ranges (mid := 168) r7_1204_entry162 (Hyper.join_ranges (mid := 174) r7_1204_entry168 r7_1204_entry174)))) (Hyper.join_ranges (mid := 210) (Hyper.join_ranges (mid := 192) (Hyper.join_ranges (mid := 186) r7_1204_entry180 r7_1204_entry186) (Hyper.join_ranges (mid := 198) r7_1204_entry192 (Hyper.join_ranges (mid := 204) r7_1204_entry198 r7_1204_entry204))) (Hyper.join_ranges (mid := 222) (Hyper.join_ranges (mid := 216) r7_1204_entry210 r7_1204_entry216) (Hyper.join_ranges (mid := 228) r7_1204_entry222 (Hyper.join_ranges (mid := 234) r7_1204_entry228 r7_1204_entry234)))))) positive

#print axioms done7_1204

private theorem r7_1226_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 65 130 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_cuts130 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 130 195 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_cuts195 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 195 260 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_cuts260 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 260 325 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_cuts325 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226) 325 360 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry0 : Hyper.RangePasses (entryAt batch7_1226) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry6 : Hyper.RangePasses (entryAt batch7_1226) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry12 : Hyper.RangePasses (entryAt batch7_1226) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry18 : Hyper.RangePasses (entryAt batch7_1226) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry24 : Hyper.RangePasses (entryAt batch7_1226) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry30 : Hyper.RangePasses (entryAt batch7_1226) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry36 : Hyper.RangePasses (entryAt batch7_1226) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry42 : Hyper.RangePasses (entryAt batch7_1226) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry48 : Hyper.RangePasses (entryAt batch7_1226) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry54 : Hyper.RangePasses (entryAt batch7_1226) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry60 : Hyper.RangePasses (entryAt batch7_1226) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry66 : Hyper.RangePasses (entryAt batch7_1226) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry72 : Hyper.RangePasses (entryAt batch7_1226) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry78 : Hyper.RangePasses (entryAt batch7_1226) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry84 : Hyper.RangePasses (entryAt batch7_1226) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry90 : Hyper.RangePasses (entryAt batch7_1226) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry96 : Hyper.RangePasses (entryAt batch7_1226) 96 102 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry102 : Hyper.RangePasses (entryAt batch7_1226) 102 108 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry108 : Hyper.RangePasses (entryAt batch7_1226) 108 114 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry114 : Hyper.RangePasses (entryAt batch7_1226) 114 120 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry120 : Hyper.RangePasses (entryAt batch7_1226) 120 126 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry126 : Hyper.RangePasses (entryAt batch7_1226) 126 132 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry132 : Hyper.RangePasses (entryAt batch7_1226) 132 138 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry138 : Hyper.RangePasses (entryAt batch7_1226) 138 144 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry144 : Hyper.RangePasses (entryAt batch7_1226) 144 150 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry150 : Hyper.RangePasses (entryAt batch7_1226) 150 156 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry156 : Hyper.RangePasses (entryAt batch7_1226) 156 162 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry162 : Hyper.RangePasses (entryAt batch7_1226) 162 168 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry168 : Hyper.RangePasses (entryAt batch7_1226) 168 174 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry174 : Hyper.RangePasses (entryAt batch7_1226) 174 180 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry180 : Hyper.RangePasses (entryAt batch7_1226) 180 186 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry186 : Hyper.RangePasses (entryAt batch7_1226) 186 192 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry192 : Hyper.RangePasses (entryAt batch7_1226) 192 198 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry198 : Hyper.RangePasses (entryAt batch7_1226) 198 204 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry204 : Hyper.RangePasses (entryAt batch7_1226) 204 210 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry210 : Hyper.RangePasses (entryAt batch7_1226) 210 216 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry216 : Hyper.RangePasses (entryAt batch7_1226) 216 222 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry222 : Hyper.RangePasses (entryAt batch7_1226) 222 228 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry228 : Hyper.RangePasses (entryAt batch7_1226) 228 234 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry234 : Hyper.RangePasses (entryAt batch7_1226) 234 240 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry240 : Hyper.RangePasses (entryAt batch7_1226) 240 246 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry246 : Hyper.RangePasses (entryAt batch7_1226) 246 252 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry252 : Hyper.RangePasses (entryAt batch7_1226) 252 258 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry258 : Hyper.RangePasses (entryAt batch7_1226) 258 264 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry264 : Hyper.RangePasses (entryAt batch7_1226) 264 270 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry270 : Hyper.RangePasses (entryAt batch7_1226) 270 276 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_entry276 : Hyper.RangePasses (entryAt batch7_1226) 276 282 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_1226_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_1226 words7_1226 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_1226_singles0 (Hyper.join_ranges (mid := 60) r7_1226_singles30 r7_1226_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_1226_pairs0 r7_1226_pairs5) (Hyper.join_ranges (mid := 15) r7_1226_pairs10 r7_1226_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_1226_pairs20 r7_1226_pairs25) (Hyper.join_ranges (mid := 35) r7_1226_pairs30 r7_1226_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_1226_pairs40 r7_1226_pairs45) (Hyper.join_ranges (mid := 55) r7_1226_pairs50 r7_1226_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_1226_pairs60 r7_1226_pairs65) (Hyper.join_ranges (mid := 75) r7_1226_pairs70 (Hyper.join_ranges (mid := 80) r7_1226_pairs75 r7_1226_pairs80))))),(Hyper.join_ranges (mid := 195) (Hyper.join_ranges (mid := 65) r7_1226_cuts0 (Hyper.join_ranges (mid := 130) r7_1226_cuts65 r7_1226_cuts130)) (Hyper.join_ranges (mid := 260) r7_1226_cuts195 (Hyper.join_ranges (mid := 325) r7_1226_cuts260 r7_1226_cuts325)))⟩

private theorem r7_1226_matrix : Hyper.Fast.coherent root7_1226.anchor Five.pool.size = true := by decide +kernel
private theorem r7_1226_baseOK : root7_1226.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_1226 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_1226 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_1226_tests r7_1226_matrix r7_1226_baseOK (Hyper.join_ranges (mid := 138) (Hyper.join_ranges (mid := 66) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r7_1226_entry0 r7_1226_entry6) (Hyper.join_ranges (mid := 18) r7_1226_entry12 (Hyper.join_ranges (mid := 24) r7_1226_entry18 r7_1226_entry24))) (Hyper.join_ranges (mid := 48) (Hyper.join_ranges (mid := 36) r7_1226_entry30 (Hyper.join_ranges (mid := 42) r7_1226_entry36 r7_1226_entry42)) (Hyper.join_ranges (mid := 54) r7_1226_entry48 (Hyper.join_ranges (mid := 60) r7_1226_entry54 r7_1226_entry60)))) (Hyper.join_ranges (mid := 102) (Hyper.join_ranges (mid := 84) (Hyper.join_ranges (mid := 72) r7_1226_entry66 (Hyper.join_ranges (mid := 78) r7_1226_entry72 r7_1226_entry78)) (Hyper.join_ranges (mid := 90) r7_1226_entry84 (Hyper.join_ranges (mid := 96) r7_1226_entry90 r7_1226_entry96))) (Hyper.join_ranges (mid := 120) (Hyper.join_ranges (mid := 108) r7_1226_entry102 (Hyper.join_ranges (mid := 114) r7_1226_entry108 r7_1226_entry114)) (Hyper.join_ranges (mid := 126) r7_1226_entry120 (Hyper.join_ranges (mid := 132) r7_1226_entry126 r7_1226_entry132))))) (Hyper.join_ranges (mid := 210) (Hyper.join_ranges (mid := 174) (Hyper.join_ranges (mid := 156) (Hyper.join_ranges (mid := 144) r7_1226_entry138 (Hyper.join_ranges (mid := 150) r7_1226_entry144 r7_1226_entry150)) (Hyper.join_ranges (mid := 162) r7_1226_entry156 (Hyper.join_ranges (mid := 168) r7_1226_entry162 r7_1226_entry168))) (Hyper.join_ranges (mid := 192) (Hyper.join_ranges (mid := 180) r7_1226_entry174 (Hyper.join_ranges (mid := 186) r7_1226_entry180 r7_1226_entry186)) (Hyper.join_ranges (mid := 198) r7_1226_entry192 (Hyper.join_ranges (mid := 204) r7_1226_entry198 r7_1226_entry204)))) (Hyper.join_ranges (mid := 246) (Hyper.join_ranges (mid := 228) (Hyper.join_ranges (mid := 216) r7_1226_entry210 (Hyper.join_ranges (mid := 222) r7_1226_entry216 r7_1226_entry222)) (Hyper.join_ranges (mid := 234) r7_1226_entry228 (Hyper.join_ranges (mid := 240) r7_1226_entry234 r7_1226_entry240))) (Hyper.join_ranges (mid := 264) (Hyper.join_ranges (mid := 252) r7_1226_entry246 (Hyper.join_ranges (mid := 258) r7_1226_entry252 r7_1226_entry258)) (Hyper.join_ranges (mid := 270) r7_1226_entry264 (Hyper.join_ranges (mid := 276) r7_1226_entry270 r7_1226_entry276)))))) positive

#print axioms done7_1226
end ThreeProblems.FCSearch.PairedRows
