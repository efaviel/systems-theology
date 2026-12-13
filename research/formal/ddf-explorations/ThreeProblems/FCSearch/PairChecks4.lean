import FCSearch.PairRows4
import FCSearch.PairSubject
import FCSearch.TenMoves
import FCSearch.PackedSeven

namespace ThreeProblems.FCSearch.PairedRows
open ThreeProblems.FCDual ThreeProblems.FCSearch.PairSubject
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem r7_3265_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265) 65 126 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry0 : Hyper.RangePasses (entryAt batch7_3265) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry6 : Hyper.RangePasses (entryAt batch7_3265) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry12 : Hyper.RangePasses (entryAt batch7_3265) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry18 : Hyper.RangePasses (entryAt batch7_3265) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry24 : Hyper.RangePasses (entryAt batch7_3265) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry30 : Hyper.RangePasses (entryAt batch7_3265) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry36 : Hyper.RangePasses (entryAt batch7_3265) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry42 : Hyper.RangePasses (entryAt batch7_3265) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry48 : Hyper.RangePasses (entryAt batch7_3265) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry54 : Hyper.RangePasses (entryAt batch7_3265) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry60 : Hyper.RangePasses (entryAt batch7_3265) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry66 : Hyper.RangePasses (entryAt batch7_3265) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry72 : Hyper.RangePasses (entryAt batch7_3265) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry78 : Hyper.RangePasses (entryAt batch7_3265) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_entry84 : Hyper.RangePasses (entryAt batch7_3265) 84 85 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3265_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_3265 words7_3265 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_3265_singles0 (Hyper.join_ranges (mid := 60) r7_3265_singles30 r7_3265_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_3265_pairs0 r7_3265_pairs5) (Hyper.join_ranges (mid := 15) r7_3265_pairs10 r7_3265_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_3265_pairs20 r7_3265_pairs25) (Hyper.join_ranges (mid := 35) r7_3265_pairs30 r7_3265_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_3265_pairs40 r7_3265_pairs45) (Hyper.join_ranges (mid := 55) r7_3265_pairs50 r7_3265_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_3265_pairs60 r7_3265_pairs65) (Hyper.join_ranges (mid := 75) r7_3265_pairs70 (Hyper.join_ranges (mid := 80) r7_3265_pairs75 r7_3265_pairs80))))),(Hyper.join_ranges (mid := 65) r7_3265_cuts0 r7_3265_cuts65)⟩

private theorem r7_3265_matrix : Hyper.Fast.coherent root7_3265.anchor Five.pool.size = true := by decide +kernel
private theorem r7_3265_baseOK : root7_3265.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_3265 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_3265 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_3265_tests r7_3265_matrix r7_3265_baseOK (Hyper.join_ranges (mid := 42) (Hyper.join_ranges (mid := 18) (Hyper.join_ranges (mid := 6) r7_3265_entry0 (Hyper.join_ranges (mid := 12) r7_3265_entry6 r7_3265_entry12)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 24) r7_3265_entry18 r7_3265_entry24) (Hyper.join_ranges (mid := 36) r7_3265_entry30 r7_3265_entry36))) (Hyper.join_ranges (mid := 66) (Hyper.join_ranges (mid := 54) (Hyper.join_ranges (mid := 48) r7_3265_entry42 r7_3265_entry48) (Hyper.join_ranges (mid := 60) r7_3265_entry54 r7_3265_entry60)) (Hyper.join_ranges (mid := 78) (Hyper.join_ranges (mid := 72) r7_3265_entry66 r7_3265_entry72) (Hyper.join_ranges (mid := 84) r7_3265_entry78 r7_3265_entry84)))) positive

#print axioms done7_3265

private theorem r7_3311_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 65 130 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_cuts130 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311) 130 183 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry0 : Hyper.RangePasses (entryAt batch7_3311) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry6 : Hyper.RangePasses (entryAt batch7_3311) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry12 : Hyper.RangePasses (entryAt batch7_3311) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry18 : Hyper.RangePasses (entryAt batch7_3311) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry24 : Hyper.RangePasses (entryAt batch7_3311) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry30 : Hyper.RangePasses (entryAt batch7_3311) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry36 : Hyper.RangePasses (entryAt batch7_3311) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry42 : Hyper.RangePasses (entryAt batch7_3311) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry48 : Hyper.RangePasses (entryAt batch7_3311) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry54 : Hyper.RangePasses (entryAt batch7_3311) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry60 : Hyper.RangePasses (entryAt batch7_3311) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry66 : Hyper.RangePasses (entryAt batch7_3311) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry72 : Hyper.RangePasses (entryAt batch7_3311) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry78 : Hyper.RangePasses (entryAt batch7_3311) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry84 : Hyper.RangePasses (entryAt batch7_3311) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_entry90 : Hyper.RangePasses (entryAt batch7_3311) 90 91 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3311_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_3311 words7_3311 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_3311_singles0 (Hyper.join_ranges (mid := 60) r7_3311_singles30 r7_3311_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_3311_pairs0 r7_3311_pairs5) (Hyper.join_ranges (mid := 15) r7_3311_pairs10 r7_3311_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_3311_pairs20 r7_3311_pairs25) (Hyper.join_ranges (mid := 35) r7_3311_pairs30 r7_3311_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_3311_pairs40 r7_3311_pairs45) (Hyper.join_ranges (mid := 55) r7_3311_pairs50 r7_3311_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_3311_pairs60 r7_3311_pairs65) (Hyper.join_ranges (mid := 75) r7_3311_pairs70 (Hyper.join_ranges (mid := 80) r7_3311_pairs75 r7_3311_pairs80))))),(Hyper.join_ranges (mid := 65) r7_3311_cuts0 (Hyper.join_ranges (mid := 130) r7_3311_cuts65 r7_3311_cuts130))⟩

private theorem r7_3311_matrix : Hyper.Fast.coherent root7_3311.anchor Five.pool.size = true := by decide +kernel
private theorem r7_3311_baseOK : root7_3311.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_3311 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_3311 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_3311_tests r7_3311_matrix r7_3311_baseOK (Hyper.join_ranges (mid := 48) (Hyper.join_ranges (mid := 24) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r7_3311_entry0 r7_3311_entry6) (Hyper.join_ranges (mid := 18) r7_3311_entry12 r7_3311_entry18)) (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 30) r7_3311_entry24 r7_3311_entry30) (Hyper.join_ranges (mid := 42) r7_3311_entry36 r7_3311_entry42))) (Hyper.join_ranges (mid := 72) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 54) r7_3311_entry48 r7_3311_entry54) (Hyper.join_ranges (mid := 66) r7_3311_entry60 r7_3311_entry66)) (Hyper.join_ranges (mid := 84) (Hyper.join_ranges (mid := 78) r7_3311_entry72 r7_3311_entry78) (Hyper.join_ranges (mid := 90) r7_3311_entry84 r7_3311_entry90)))) positive

#print axioms done7_3311

private theorem r7_3389_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 65 130 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_cuts130 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 130 195 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_cuts195 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 195 260 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_cuts260 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 260 325 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_cuts325 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 325 390 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_cuts390 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389) 390 405 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry0 : Hyper.RangePasses (entryAt batch7_3389) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry6 : Hyper.RangePasses (entryAt batch7_3389) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry12 : Hyper.RangePasses (entryAt batch7_3389) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry18 : Hyper.RangePasses (entryAt batch7_3389) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry24 : Hyper.RangePasses (entryAt batch7_3389) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry30 : Hyper.RangePasses (entryAt batch7_3389) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry36 : Hyper.RangePasses (entryAt batch7_3389) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry42 : Hyper.RangePasses (entryAt batch7_3389) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry48 : Hyper.RangePasses (entryAt batch7_3389) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry54 : Hyper.RangePasses (entryAt batch7_3389) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry60 : Hyper.RangePasses (entryAt batch7_3389) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry66 : Hyper.RangePasses (entryAt batch7_3389) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry72 : Hyper.RangePasses (entryAt batch7_3389) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry78 : Hyper.RangePasses (entryAt batch7_3389) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry84 : Hyper.RangePasses (entryAt batch7_3389) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_entry90 : Hyper.RangePasses (entryAt batch7_3389) 90 94 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3389_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_3389 words7_3389 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_3389_singles0 (Hyper.join_ranges (mid := 60) r7_3389_singles30 r7_3389_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_3389_pairs0 r7_3389_pairs5) (Hyper.join_ranges (mid := 15) r7_3389_pairs10 r7_3389_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_3389_pairs20 r7_3389_pairs25) (Hyper.join_ranges (mid := 35) r7_3389_pairs30 r7_3389_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_3389_pairs40 r7_3389_pairs45) (Hyper.join_ranges (mid := 55) r7_3389_pairs50 r7_3389_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_3389_pairs60 r7_3389_pairs65) (Hyper.join_ranges (mid := 75) r7_3389_pairs70 (Hyper.join_ranges (mid := 80) r7_3389_pairs75 r7_3389_pairs80))))),(Hyper.join_ranges (mid := 195) (Hyper.join_ranges (mid := 65) r7_3389_cuts0 (Hyper.join_ranges (mid := 130) r7_3389_cuts65 r7_3389_cuts130)) (Hyper.join_ranges (mid := 325) (Hyper.join_ranges (mid := 260) r7_3389_cuts195 r7_3389_cuts260) (Hyper.join_ranges (mid := 390) r7_3389_cuts325 r7_3389_cuts390)))⟩

private theorem r7_3389_matrix : Hyper.Fast.coherent root7_3389.anchor Five.pool.size = true := by decide +kernel
private theorem r7_3389_baseOK : root7_3389.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_3389 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_3389 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_3389_tests r7_3389_matrix r7_3389_baseOK (Hyper.join_ranges (mid := 48) (Hyper.join_ranges (mid := 24) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r7_3389_entry0 r7_3389_entry6) (Hyper.join_ranges (mid := 18) r7_3389_entry12 r7_3389_entry18)) (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 30) r7_3389_entry24 r7_3389_entry30) (Hyper.join_ranges (mid := 42) r7_3389_entry36 r7_3389_entry42))) (Hyper.join_ranges (mid := 72) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 54) r7_3389_entry48 r7_3389_entry54) (Hyper.join_ranges (mid := 66) r7_3389_entry60 r7_3389_entry66)) (Hyper.join_ranges (mid := 84) (Hyper.join_ranges (mid := 78) r7_3389_entry72 r7_3389_entry78) (Hyper.join_ranges (mid := 90) r7_3389_entry84 r7_3389_entry90)))) positive

#print axioms done7_3389

private theorem r7_3799_singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry0 : Hyper.RangePasses (entryAt batch7_3799) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry6 : Hyper.RangePasses (entryAt batch7_3799) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry12 : Hyper.RangePasses (entryAt batch7_3799) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry18 : Hyper.RangePasses (entryAt batch7_3799) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry24 : Hyper.RangePasses (entryAt batch7_3799) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry30 : Hyper.RangePasses (entryAt batch7_3799) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry36 : Hyper.RangePasses (entryAt batch7_3799) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry42 : Hyper.RangePasses (entryAt batch7_3799) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry48 : Hyper.RangePasses (entryAt batch7_3799) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry54 : Hyper.RangePasses (entryAt batch7_3799) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry60 : Hyper.RangePasses (entryAt batch7_3799) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry66 : Hyper.RangePasses (entryAt batch7_3799) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry72 : Hyper.RangePasses (entryAt batch7_3799) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry78 : Hyper.RangePasses (entryAt batch7_3799) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry84 : Hyper.RangePasses (entryAt batch7_3799) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry90 : Hyper.RangePasses (entryAt batch7_3799) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_entry96 : Hyper.RangePasses (entryAt batch7_3799) 96 102 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem r7_3799_tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_3799 words7_3799 :=
  ⟨(Hyper.join_ranges (mid := 30) r7_3799_singles0 (Hyper.join_ranges (mid := 60) r7_3799_singles30 r7_3799_singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) r7_3799_pairs0 r7_3799_pairs5) (Hyper.join_ranges (mid := 15) r7_3799_pairs10 r7_3799_pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) r7_3799_pairs20 r7_3799_pairs25) (Hyper.join_ranges (mid := 35) r7_3799_pairs30 r7_3799_pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) r7_3799_pairs40 r7_3799_pairs45) (Hyper.join_ranges (mid := 55) r7_3799_pairs50 r7_3799_pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) r7_3799_pairs60 r7_3799_pairs65) (Hyper.join_ranges (mid := 75) r7_3799_pairs70 (Hyper.join_ranges (mid := 80) r7_3799_pairs75 r7_3799_pairs80))))),r7_3799_cuts0⟩

private theorem r7_3799_matrix : Hyper.Fast.coherent root7_3799.anchor Five.pool.size = true := by decide +kernel
private theorem r7_3799_baseOK : root7_3799.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_3799 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_3799 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  r7_3799_tests r7_3799_matrix r7_3799_baseOK (Hyper.join_ranges (mid := 48) (Hyper.join_ranges (mid := 24) (Hyper.join_ranges (mid := 12) (Hyper.join_ranges (mid := 6) r7_3799_entry0 r7_3799_entry6) (Hyper.join_ranges (mid := 18) r7_3799_entry12 r7_3799_entry18)) (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 30) r7_3799_entry24 r7_3799_entry30) (Hyper.join_ranges (mid := 42) r7_3799_entry36 r7_3799_entry42))) (Hyper.join_ranges (mid := 72) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 54) r7_3799_entry48 r7_3799_entry54) (Hyper.join_ranges (mid := 66) r7_3799_entry60 r7_3799_entry66)) (Hyper.join_ranges (mid := 84) (Hyper.join_ranges (mid := 78) r7_3799_entry72 r7_3799_entry78) (Hyper.join_ranges (mid := 90) r7_3799_entry84 (Hyper.join_ranges (mid := 96) r7_3799_entry90 r7_3799_entry96))))) positive

#print axioms done7_3799
end ThreeProblems.FCSearch.PairedRows
