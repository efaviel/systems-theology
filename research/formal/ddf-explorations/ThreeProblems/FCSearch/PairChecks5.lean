import FCSearch.PairRows5
import FCSearch.PairSubject
import FCSearch.TenMoves
import FCSearch.PackedSeven

namespace ThreeProblems.FCSearch.PairedRows
open ThreeProblems.FCDual ThreeProblems.FCSearch.PairSubject
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem r7_3802_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802) 0 9 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry0 : Hyper.RangePasses (entryAt batch7_3802) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry6 : Hyper.RangePasses (entryAt batch7_3802) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry12 : Hyper.RangePasses (entryAt batch7_3802) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry18 : Hyper.RangePasses (entryAt batch7_3802) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry24 : Hyper.RangePasses (entryAt batch7_3802) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry30 : Hyper.RangePasses (entryAt batch7_3802) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry36 : Hyper.RangePasses (entryAt batch7_3802) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry42 : Hyper.RangePasses (entryAt batch7_3802) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry48 : Hyper.RangePasses (entryAt batch7_3802) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry54 : Hyper.RangePasses (entryAt batch7_3802) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry60 : Hyper.RangePasses (entryAt batch7_3802) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry66 : Hyper.RangePasses (entryAt batch7_3802) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry72 : Hyper.RangePasses (entryAt batch7_3802) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry78 : Hyper.RangePasses (entryAt batch7_3802) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry84 : Hyper.RangePasses (entryAt batch7_3802) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_entry90 : Hyper.RangePasses (entryAt batch7_3802) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3802_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_3802 words7_3802 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_3802_singles0 (Hyper.join_ranges (mid := 60) r7_3802_singles30 r7_3802_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_3802_pairs0 r7_3802_pairs5) (Hyper.join_ranges (mid := 15) r7_3802_pairs10 r7_3802_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_3802_pairs20 r7_3802_pairs25) (Hyper.join_ranges (mid := 35) r7_3802_pairs30 r7_3802_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_3802_pairs40 r7_3802_pairs45) (Hyper.join_ranges (mid := 55) r7_3802_pairs50 r7_3802_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_3802_pairs60 r7_3802_pairs65) (Hyper.join_ranges (mid := 75) r7_3802_pairs70 (Hyper.join_ranges (mid := 80) r7_3802_pairs75 r7_3802_pairs80))))),r7_3802_cuts0⟩

private theorem r7_3802_matrix : Hyper.Fast.coherent root7_3802.anchor Five.pool.size = true := by decide +kernel
private theorem r7_3802_baseOK : root7_3802.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_3802 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_3802 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_3802_tests r7_3802_matrix r7_3802_baseOK (Hyper.join_ranges (mid := 48) (Hyper.join_ranges (mid := 24) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r7_3802_entry0 r7_3802_entry6) (Hyper.join_ranges (mid := 18) r7_3802_entry12 r7_3802_entry18)) (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 30) r7_3802_entry24 r7_3802_entry30) (Hyper.join_ranges (mid := 42) r7_3802_entry36 r7_3802_entry42))) (Hyper.join_ranges (mid := 72) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 54) r7_3802_entry48 r7_3802_entry54) (Hyper.join_ranges (mid := 66) r7_3802_entry60 r7_3802_entry66)) (Hyper.join_ranges (mid := 84) (Hyper.join_ranges (mid := 78) r7_3802_entry72 r7_3802_entry78) (Hyper.join_ranges (mid := 90) r7_3802_entry84 r7_3802_entry90)))) positive

#print axioms done7_3802

private theorem r7_3803_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803) 0 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry0 : Hyper.RangePasses (entryAt batch7_3803) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry6 : Hyper.RangePasses (entryAt batch7_3803) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry12 : Hyper.RangePasses (entryAt batch7_3803) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry18 : Hyper.RangePasses (entryAt batch7_3803) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry24 : Hyper.RangePasses (entryAt batch7_3803) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry30 : Hyper.RangePasses (entryAt batch7_3803) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry36 : Hyper.RangePasses (entryAt batch7_3803) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry42 : Hyper.RangePasses (entryAt batch7_3803) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry48 : Hyper.RangePasses (entryAt batch7_3803) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry54 : Hyper.RangePasses (entryAt batch7_3803) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry60 : Hyper.RangePasses (entryAt batch7_3803) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry66 : Hyper.RangePasses (entryAt batch7_3803) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry72 : Hyper.RangePasses (entryAt batch7_3803) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry78 : Hyper.RangePasses (entryAt batch7_3803) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry84 : Hyper.RangePasses (entryAt batch7_3803) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_entry90 : Hyper.RangePasses (entryAt batch7_3803) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3803_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_3803 words7_3803 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_3803_singles0 (Hyper.join_ranges (mid := 60) r7_3803_singles30 r7_3803_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_3803_pairs0 r7_3803_pairs5) (Hyper.join_ranges (mid := 15) r7_3803_pairs10 r7_3803_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_3803_pairs20 r7_3803_pairs25) (Hyper.join_ranges (mid := 35) r7_3803_pairs30 r7_3803_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_3803_pairs40 r7_3803_pairs45) (Hyper.join_ranges (mid := 55) r7_3803_pairs50 r7_3803_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_3803_pairs60 r7_3803_pairs65) (Hyper.join_ranges (mid := 75) r7_3803_pairs70 (Hyper.join_ranges (mid := 80) r7_3803_pairs75 r7_3803_pairs80))))),r7_3803_cuts0⟩

private theorem r7_3803_matrix : Hyper.Fast.coherent root7_3803.anchor Five.pool.size = true := by decide +kernel
private theorem r7_3803_baseOK : root7_3803.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_3803 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_3803 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_3803_tests r7_3803_matrix r7_3803_baseOK (Hyper.join_ranges (mid := 48) (Hyper.join_ranges (mid := 24) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r7_3803_entry0 r7_3803_entry6) (Hyper.join_ranges (mid := 18) r7_3803_entry12 r7_3803_entry18)) (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 30) r7_3803_entry24 r7_3803_entry30) (Hyper.join_ranges (mid := 42) r7_3803_entry36 r7_3803_entry42))) (Hyper.join_ranges (mid := 72) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 54) r7_3803_entry48 r7_3803_entry54) (Hyper.join_ranges (mid := 66) r7_3803_entry60 r7_3803_entry66)) (Hyper.join_ranges (mid := 84) (Hyper.join_ranges (mid := 78) r7_3803_entry72 r7_3803_entry78) (Hyper.join_ranges (mid := 90) r7_3803_entry84 r7_3803_entry90)))) positive

#print axioms done7_3803
end ThreeProblems.FCSearch.PairedRows
