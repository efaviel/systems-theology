import FCSearch.PairRows3
import FCSearch.PairSubject
import FCSearch.TenMoves
import FCSearch.PackedSeven

namespace ThreeProblems.FCSearch.PairedRows
open ThreeProblems.FCDual ThreeProblems.FCSearch.PairSubject
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem r7_2299_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299) 0 32 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry0 : Hyper.RangePasses (entryAt batch7_2299) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry6 : Hyper.RangePasses (entryAt batch7_2299) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry12 : Hyper.RangePasses (entryAt batch7_2299) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry18 : Hyper.RangePasses (entryAt batch7_2299) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry24 : Hyper.RangePasses (entryAt batch7_2299) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry30 : Hyper.RangePasses (entryAt batch7_2299) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry36 : Hyper.RangePasses (entryAt batch7_2299) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry42 : Hyper.RangePasses (entryAt batch7_2299) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry48 : Hyper.RangePasses (entryAt batch7_2299) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry54 : Hyper.RangePasses (entryAt batch7_2299) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry60 : Hyper.RangePasses (entryAt batch7_2299) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_entry66 : Hyper.RangePasses (entryAt batch7_2299) 66 69 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2299_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_2299 words7_2299 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_2299_singles0 (Hyper.join_ranges (mid := 60) r7_2299_singles30 r7_2299_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_2299_pairs0 r7_2299_pairs5) (Hyper.join_ranges (mid := 15) r7_2299_pairs10 r7_2299_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_2299_pairs20 r7_2299_pairs25) (Hyper.join_ranges (mid := 35) r7_2299_pairs30 r7_2299_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_2299_pairs40 r7_2299_pairs45) (Hyper.join_ranges (mid := 55) r7_2299_pairs50 r7_2299_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_2299_pairs60 r7_2299_pairs65) (Hyper.join_ranges (mid := 75) r7_2299_pairs70 (Hyper.join_ranges (mid := 80) r7_2299_pairs75 r7_2299_pairs80))))),r7_2299_cuts0⟩

private theorem r7_2299_matrix : Hyper.Fast.coherent root7_2299.anchor Five.pool.size = true := by decide +kernel
private theorem r7_2299_baseOK : root7_2299.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_2299 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_2299 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_2299_tests r7_2299_matrix r7_2299_baseOK (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 18) (Hyper.join_ranges (mid := 6) r7_2299_entry0 (Hyper.join_ranges (mid := 12) r7_2299_entry6 r7_2299_entry12)) (Hyper.join_ranges (mid := 24) r7_2299_entry18 (Hyper.join_ranges (mid := 30) r7_2299_entry24 r7_2299_entry30))) (Hyper.join_ranges (mid := 54) (Hyper.join_ranges (mid := 42) r7_2299_entry36 (Hyper.join_ranges (mid := 48) r7_2299_entry42 r7_2299_entry48)) (Hyper.join_ranges (mid := 60) r7_2299_entry54 (Hyper.join_ranges (mid := 66) r7_2299_entry60 r7_2299_entry66)))) positive

#print axioms done7_2299

private theorem r7_2563_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 65 130 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_cuts130 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563) 130 167 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry0 : Hyper.RangePasses (entryAt batch7_2563) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry6 : Hyper.RangePasses (entryAt batch7_2563) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry12 : Hyper.RangePasses (entryAt batch7_2563) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry18 : Hyper.RangePasses (entryAt batch7_2563) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry24 : Hyper.RangePasses (entryAt batch7_2563) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry30 : Hyper.RangePasses (entryAt batch7_2563) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry36 : Hyper.RangePasses (entryAt batch7_2563) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry42 : Hyper.RangePasses (entryAt batch7_2563) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry48 : Hyper.RangePasses (entryAt batch7_2563) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry54 : Hyper.RangePasses (entryAt batch7_2563) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry60 : Hyper.RangePasses (entryAt batch7_2563) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry66 : Hyper.RangePasses (entryAt batch7_2563) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry72 : Hyper.RangePasses (entryAt batch7_2563) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry78 : Hyper.RangePasses (entryAt batch7_2563) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_entry84 : Hyper.RangePasses (entryAt batch7_2563) 84 87 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2563_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_2563 words7_2563 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_2563_singles0 (Hyper.join_ranges (mid := 60) r7_2563_singles30 r7_2563_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_2563_pairs0 r7_2563_pairs5) (Hyper.join_ranges (mid := 15) r7_2563_pairs10 r7_2563_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_2563_pairs20 r7_2563_pairs25) (Hyper.join_ranges (mid := 35) r7_2563_pairs30 r7_2563_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_2563_pairs40 r7_2563_pairs45) (Hyper.join_ranges (mid := 55) r7_2563_pairs50 r7_2563_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_2563_pairs60 r7_2563_pairs65) (Hyper.join_ranges (mid := 75) r7_2563_pairs70 (Hyper.join_ranges (mid := 80) r7_2563_pairs75 r7_2563_pairs80))))),(Hyper.join_ranges (mid := 65) r7_2563_cuts0 (Hyper.join_ranges (mid := 130) r7_2563_cuts65 r7_2563_cuts130))⟩

private theorem r7_2563_matrix : Hyper.Fast.coherent root7_2563.anchor Five.pool.size = true := by decide +kernel
private theorem r7_2563_baseOK : root7_2563.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_2563 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_2563 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_2563_tests r7_2563_matrix r7_2563_baseOK (Hyper.join_ranges (mid := 42) (Hyper.join_ranges (mid := 18) (Hyper.join_ranges (mid := 6) r7_2563_entry0 (Hyper.join_ranges (mid := 12) r7_2563_entry6 r7_2563_entry12)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 24) r7_2563_entry18 r7_2563_entry24) (Hyper.join_ranges (mid := 36) r7_2563_entry30 r7_2563_entry36))) (Hyper.join_ranges (mid := 66) (Hyper.join_ranges (mid := 54) (Hyper.join_ranges (mid := 48) r7_2563_entry42 r7_2563_entry48) (Hyper.join_ranges (mid := 60) r7_2563_entry54 r7_2563_entry60)) (Hyper.join_ranges (mid := 78) (Hyper.join_ranges (mid := 72) r7_2563_entry66 r7_2563_entry72) (Hyper.join_ranges (mid := 84) r7_2563_entry78 r7_2563_entry84)))) positive

#print axioms done7_2563

private theorem r7_2978_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978) 0 22 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry0 : Hyper.RangePasses (entryAt batch7_2978) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry6 : Hyper.RangePasses (entryAt batch7_2978) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry12 : Hyper.RangePasses (entryAt batch7_2978) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry18 : Hyper.RangePasses (entryAt batch7_2978) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry24 : Hyper.RangePasses (entryAt batch7_2978) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry30 : Hyper.RangePasses (entryAt batch7_2978) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry36 : Hyper.RangePasses (entryAt batch7_2978) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry42 : Hyper.RangePasses (entryAt batch7_2978) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry48 : Hyper.RangePasses (entryAt batch7_2978) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry54 : Hyper.RangePasses (entryAt batch7_2978) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry60 : Hyper.RangePasses (entryAt batch7_2978) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry66 : Hyper.RangePasses (entryAt batch7_2978) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry72 : Hyper.RangePasses (entryAt batch7_2978) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry78 : Hyper.RangePasses (entryAt batch7_2978) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_entry84 : Hyper.RangePasses (entryAt batch7_2978) 84 86 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_2978_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_2978 words7_2978 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_2978_singles0 (Hyper.join_ranges (mid := 60) r7_2978_singles30 r7_2978_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_2978_pairs0 r7_2978_pairs5) (Hyper.join_ranges (mid := 15) r7_2978_pairs10 r7_2978_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_2978_pairs20 r7_2978_pairs25) (Hyper.join_ranges (mid := 35) r7_2978_pairs30 r7_2978_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_2978_pairs40 r7_2978_pairs45) (Hyper.join_ranges (mid := 55) r7_2978_pairs50 r7_2978_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_2978_pairs60 r7_2978_pairs65) (Hyper.join_ranges (mid := 75) r7_2978_pairs70 (Hyper.join_ranges (mid := 80) r7_2978_pairs75 r7_2978_pairs80))))),r7_2978_cuts0⟩

private theorem r7_2978_matrix : Hyper.Fast.coherent root7_2978.anchor Five.pool.size = true := by decide +kernel
private theorem r7_2978_baseOK : root7_2978.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_2978 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_2978 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_2978_tests r7_2978_matrix r7_2978_baseOK (Hyper.join_ranges (mid := 42) (Hyper.join_ranges (mid := 18) (Hyper.join_ranges (mid := 6) r7_2978_entry0 (Hyper.join_ranges (mid := 12) r7_2978_entry6 r7_2978_entry12)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 24) r7_2978_entry18 r7_2978_entry24) (Hyper.join_ranges (mid := 36) r7_2978_entry30 r7_2978_entry36))) (Hyper.join_ranges (mid := 66) (Hyper.join_ranges (mid := 54) (Hyper.join_ranges (mid := 48) r7_2978_entry42 r7_2978_entry48) (Hyper.join_ranges (mid := 60) r7_2978_entry54 r7_2978_entry60)) (Hyper.join_ranges (mid := 78) (Hyper.join_ranges (mid := 72) r7_2978_entry66 r7_2978_entry72) (Hyper.join_ranges (mid := 84) r7_2978_entry78 r7_2978_entry84)))) positive

#print axioms done7_2978

private theorem r7_3118_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118) 0 17 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry0 : Hyper.RangePasses (entryAt batch7_3118) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry6 : Hyper.RangePasses (entryAt batch7_3118) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry12 : Hyper.RangePasses (entryAt batch7_3118) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry18 : Hyper.RangePasses (entryAt batch7_3118) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry24 : Hyper.RangePasses (entryAt batch7_3118) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry30 : Hyper.RangePasses (entryAt batch7_3118) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry36 : Hyper.RangePasses (entryAt batch7_3118) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry42 : Hyper.RangePasses (entryAt batch7_3118) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry48 : Hyper.RangePasses (entryAt batch7_3118) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry54 : Hyper.RangePasses (entryAt batch7_3118) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry60 : Hyper.RangePasses (entryAt batch7_3118) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry66 : Hyper.RangePasses (entryAt batch7_3118) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_entry72 : Hyper.RangePasses (entryAt batch7_3118) 72 73 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3118_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_3118 words7_3118 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_3118_singles0 (Hyper.join_ranges (mid := 60) r7_3118_singles30 r7_3118_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_3118_pairs0 r7_3118_pairs5) (Hyper.join_ranges (mid := 15) r7_3118_pairs10 r7_3118_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_3118_pairs20 r7_3118_pairs25) (Hyper.join_ranges (mid := 35) r7_3118_pairs30 r7_3118_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_3118_pairs40 r7_3118_pairs45) (Hyper.join_ranges (mid := 55) r7_3118_pairs50 r7_3118_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_3118_pairs60 r7_3118_pairs65) (Hyper.join_ranges (mid := 75) r7_3118_pairs70 (Hyper.join_ranges (mid := 80) r7_3118_pairs75 r7_3118_pairs80))))),r7_3118_cuts0⟩

private theorem r7_3118_matrix : Hyper.Fast.coherent root7_3118.anchor Five.pool.size = true := by decide +kernel
private theorem r7_3118_baseOK : root7_3118.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_3118 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_3118 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_3118_tests r7_3118_matrix r7_3118_baseOK (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 18) (Hyper.join_ranges (mid := 6) r7_3118_entry0 (Hyper.join_ranges (mid := 12) r7_3118_entry6 r7_3118_entry12)) (Hyper.join_ranges (mid := 24) r7_3118_entry18 (Hyper.join_ranges (mid := 30) r7_3118_entry24 r7_3118_entry30))) (Hyper.join_ranges (mid := 54) (Hyper.join_ranges (mid := 42) r7_3118_entry36 (Hyper.join_ranges (mid := 48) r7_3118_entry42 r7_3118_entry48)) (Hyper.join_ranges (mid := 66) (Hyper.join_ranges (mid := 60) r7_3118_entry54 r7_3118_entry60) (Hyper.join_ranges (mid := 72) r7_3118_entry66 r7_3118_entry72)))) positive

#print axioms done7_3118
end ThreeProblems.FCSearch.PairedRows
