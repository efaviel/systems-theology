import FCSearch.PairRows1
import FCSearch.PairSubject
import FCSearch.TenMoves
import FCSearch.PackedSeven

namespace ThreeProblems.FCSearch.PairedRows
open ThreeProblems.FCDual ThreeProblems.FCSearch.PairSubject
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem singles0 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 0 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem singles30 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 30 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem singles60 : Hyper.RangePasses (PackedSupport.singleAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 60 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs0 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 0 5 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs5 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 5 10 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs10 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 10 15 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs15 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 15 20 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs20 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 20 25 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs25 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 25 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs30 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 30 35 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs35 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 35 40 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs40 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 40 45 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs45 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 45 50 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs50 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 50 55 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs55 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 55 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs60 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 60 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs65 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 65 70 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs70 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 70 75 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs75 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 75 80 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem pairs80 : Hyper.RangePasses (PackedSupport.pairAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 80 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts0 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 0 65 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts65 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 65 130 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts130 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 130 195 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts195 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 195 260 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts260 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 260 325 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts325 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 325 390 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts390 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 390 455 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts455 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 455 520 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts520 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 520 585 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts585 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 585 650 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts650 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 650 715 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts715 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 715 780 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts780 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 780 845 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts845 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 845 910 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts910 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 910 975 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts975 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 975 1040 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1040 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1040 1105 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1105 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1105 1170 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1170 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1170 1235 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1235 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1235 1300 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1300 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1300 1365 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1365 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1365 1430 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1430 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1430 1495 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1495 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1495 1560 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1560 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1560 1625 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1625 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1625 1690 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1690 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1690 1755 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1755 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1755 1820 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1820 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1820 1885 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1885 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1885 1950 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts1950 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 1950 2015 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts2015 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 2015 2080 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts2080 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 2080 2145 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts2145 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 2145 2210 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts2210 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 2210 2275 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts2275 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 2275 2340 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts2340 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 2340 2405 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem cuts2405 : Hyper.RangePasses (PackedSupport.cutAt TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593) 2405 2441 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry0 : Hyper.RangePasses (entryAt batch7_593) 0 6 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry6 : Hyper.RangePasses (entryAt batch7_593) 6 12 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry12 : Hyper.RangePasses (entryAt batch7_593) 12 18 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry18 : Hyper.RangePasses (entryAt batch7_593) 18 24 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry24 : Hyper.RangePasses (entryAt batch7_593) 24 30 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry30 : Hyper.RangePasses (entryAt batch7_593) 30 36 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry36 : Hyper.RangePasses (entryAt batch7_593) 36 42 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry42 : Hyper.RangePasses (entryAt batch7_593) 42 48 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry48 : Hyper.RangePasses (entryAt batch7_593) 48 54 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry54 : Hyper.RangePasses (entryAt batch7_593) 54 60 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry60 : Hyper.RangePasses (entryAt batch7_593) 60 66 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry66 : Hyper.RangePasses (entryAt batch7_593) 66 72 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry72 : Hyper.RangePasses (entryAt batch7_593) 72 78 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry78 : Hyper.RangePasses (entryAt batch7_593) 78 84 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry84 : Hyper.RangePasses (entryAt batch7_593) 84 90 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry90 : Hyper.RangePasses (entryAt batch7_593) 90 96 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry96 : Hyper.RangePasses (entryAt batch7_593) 96 102 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry102 : Hyper.RangePasses (entryAt batch7_593) 102 108 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry108 : Hyper.RangePasses (entryAt batch7_593) 108 114 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry114 : Hyper.RangePasses (entryAt batch7_593) 114 120 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry120 : Hyper.RangePasses (entryAt batch7_593) 120 126 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry126 : Hyper.RangePasses (entryAt batch7_593) 126 132 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry132 : Hyper.RangePasses (entryAt batch7_593) 132 138 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry138 : Hyper.RangePasses (entryAt batch7_593) 138 144 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry144 : Hyper.RangePasses (entryAt batch7_593) 144 150 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry150 : Hyper.RangePasses (entryAt batch7_593) 150 156 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry156 : Hyper.RangePasses (entryAt batch7_593) 156 162 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry162 : Hyper.RangePasses (entryAt batch7_593) 162 168 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry168 : Hyper.RangePasses (entryAt batch7_593) 168 174 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry174 : Hyper.RangePasses (entryAt batch7_593) 174 180 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry180 : Hyper.RangePasses (entryAt batch7_593) 180 186 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry186 : Hyper.RangePasses (entryAt batch7_593) 186 192 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry192 : Hyper.RangePasses (entryAt batch7_593) 192 198 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry198 : Hyper.RangePasses (entryAt batch7_593) 198 204 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry204 : Hyper.RangePasses (entryAt batch7_593) 204 210 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry210 : Hyper.RangePasses (entryAt batch7_593) 210 216 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry216 : Hyper.RangePasses (entryAt batch7_593) 216 222 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry222 : Hyper.RangePasses (entryAt batch7_593) 222 228 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry228 : Hyper.RangePasses (entryAt batch7_593) 228 234 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry234 : Hyper.RangePasses (entryAt batch7_593) 234 240 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry240 : Hyper.RangePasses (entryAt batch7_593) 240 246 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry246 : Hyper.RangePasses (entryAt batch7_593) 246 252 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry252 : Hyper.RangePasses (entryAt batch7_593) 252 258 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry258 : Hyper.RangePasses (entryAt batch7_593) 258 264 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry264 : Hyper.RangePasses (entryAt batch7_593) 264 270 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry270 : Hyper.RangePasses (entryAt batch7_593) 270 276 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry276 : Hyper.RangePasses (entryAt batch7_593) 276 282 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry282 : Hyper.RangePasses (entryAt batch7_593) 282 288 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry288 : Hyper.RangePasses (entryAt batch7_593) 288 294 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry294 : Hyper.RangePasses (entryAt batch7_593) 294 300 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry300 : Hyper.RangePasses (entryAt batch7_593) 300 306 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry306 : Hyper.RangePasses (entryAt batch7_593) 306 312 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry312 : Hyper.RangePasses (entryAt batch7_593) 312 318 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem entry318 : Hyper.RangePasses (entryAt batch7_593) 318 324 :=
  Hyper.passes_of_range (by decide +kernel)

private theorem tests : PackedSupport.Tested TenMoves.tenMoves PackedSeven.codes Five.pool root7_593 words7_593 :=
  ⟨(Hyper.join_ranges (mid := 30) singles0 (Hyper.join_ranges (mid := 60) singles30 singles60)),(Hyper.join_ranges (mid := 40) (Hyper.join_ranges (mid := 20) (Hyper.join_ranges (mid := 10) (Hyper.join_ranges (mid := 5) pairs0 pairs5) (Hyper.join_ranges (mid := 15) pairs10 pairs15)) (Hyper.join_ranges (mid := 30) (Hyper.join_ranges (mid := 25) pairs20 pairs25) (Hyper.join_ranges (mid := 35) pairs30 pairs35))) (Hyper.join_ranges (mid := 60) (Hyper.join_ranges (mid := 50) (Hyper.join_ranges (mid := 45) pairs40 pairs45) (Hyper.join_ranges (mid := 55) pairs50 pairs55)) (Hyper.join_ranges (mid := 70) (Hyper.join_ranges (mid := 65) pairs60 pairs65) (Hyper.join_ranges (mid := 75) pairs70 (Hyper.join_ranges (mid := 80) pairs75 pairs80))))),(Hyper.join_ranges (mid := 1235) (Hyper.join_ranges (mid := 585) (Hyper.join_ranges (mid := 260) (Hyper.join_ranges (mid := 130) (Hyper.join_ranges (mid := 65) cuts0 cuts65) (Hyper.join_ranges (mid := 195) cuts130 cuts195)) (Hyper.join_ranges (mid := 390) (Hyper.join_ranges (mid := 325) cuts260 cuts325) (Hyper.join_ranges (mid := 455) cuts390 (Hyper.join_ranges (mid := 520) cuts455 cuts520)))) (Hyper.join_ranges (mid := 910) (Hyper.join_ranges (mid := 715) (Hyper.join_ranges (mid := 650) cuts585 cuts650) (Hyper.join_ranges (mid := 780) cuts715 (Hyper.join_ranges (mid := 845) cuts780 cuts845))) (Hyper.join_ranges (mid := 1040) (Hyper.join_ranges (mid := 975) cuts910 cuts975) (Hyper.join_ranges (mid := 1105) cuts1040 (Hyper.join_ranges (mid := 1170) cuts1105 cuts1170))))) (Hyper.join_ranges (mid := 1820) (Hyper.join_ranges (mid := 1495) (Hyper.join_ranges (mid := 1365) (Hyper.join_ranges (mid := 1300) cuts1235 cuts1300) (Hyper.join_ranges (mid := 1430) cuts1365 cuts1430)) (Hyper.join_ranges (mid := 1625) (Hyper.join_ranges (mid := 1560) cuts1495 cuts1560) (Hyper.join_ranges (mid := 1690) cuts1625 (Hyper.join_ranges (mid := 1755) cuts1690 cuts1755)))) (Hyper.join_ranges (mid := 2145) (Hyper.join_ranges (mid := 1950) (Hyper.join_ranges (mid := 1885) cuts1820 cuts1885) (Hyper.join_ranges (mid := 2015) cuts1950 (Hyper.join_ranges (mid := 2080) cuts2015 cuts2080))) (Hyper.join_ranges (mid := 2275) (Hyper.join_ranges (mid := 2210) cuts2145 cuts2210) (Hyper.join_ranges (mid := 2340) cuts2275 (Hyper.join_ranges (mid := 2405) cuts2340 cuts2405))))))⟩

private theorem matrix : Hyper.Fast.coherent root7_593.anchor Five.pool.size = true := by decide +kernel
private theorem baseOK : root7_593.anchor.base.all (· < 2^9) = true := by decide +kernel

theorem done7_593 (positive : ∀ q ∈ Seven.db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    Done batch7_593 := by_packed TenMoves.tenMoves_valid PackedSeven.codes_eq PackedSeven.bounded_db
  tests matrix baseOK (Hyper.join_ranges (mid := 162) (Hyper.join_ranges (mid := 78) (Hyper.join_ranges (mid := 36) (Hyper.join_ranges (mid := 18) (Hyper.join_ranges (mid := 6) entry0 (Hyper.join_ranges (mid := 12) entry6 entry12)) (Hyper.join_ranges (mid := 24) entry18 (Hyper.join_ranges (mid := 30) entry24 entry30))) (Hyper.join_ranges (mid := 54) (Hyper.join_ranges (mid := 42) entry36 (Hyper.join_ranges (mid := 48) entry42 entry48)) (Hyper.join_ranges (mid := 66) (Hyper.join_ranges (mid := 60) entry54 entry60) (Hyper.join_ranges (mid := 72) entry66 entry72)))) (Hyper.join_ranges (mid := 120) (Hyper.join_ranges (mid := 96) (Hyper.join_ranges (mid := 84) entry78 (Hyper.join_ranges (mid := 90) entry84 entry90)) (Hyper.join_ranges (mid := 108) (Hyper.join_ranges (mid := 102) entry96 entry102) (Hyper.join_ranges (mid := 114) entry108 entry114))) (Hyper.join_ranges (mid := 138) (Hyper.join_ranges (mid := 126) entry120 (Hyper.join_ranges (mid := 132) entry126 entry132)) (Hyper.join_ranges (mid := 150) (Hyper.join_ranges (mid := 144) entry138 entry144) (Hyper.join_ranges (mid := 156) entry150 entry156))))) (Hyper.join_ranges (mid := 240) (Hyper.join_ranges (mid := 198) (Hyper.join_ranges (mid := 180) (Hyper.join_ranges (mid := 168) entry162 (Hyper.join_ranges (mid := 174) entry168 entry174)) (Hyper.join_ranges (mid := 186) entry180 (Hyper.join_ranges (mid := 192) entry186 entry192))) (Hyper.join_ranges (mid := 216) (Hyper.join_ranges (mid := 204) entry198 (Hyper.join_ranges (mid := 210) entry204 entry210)) (Hyper.join_ranges (mid := 228) (Hyper.join_ranges (mid := 222) entry216 entry222) (Hyper.join_ranges (mid := 234) entry228 entry234)))) (Hyper.join_ranges (mid := 282) (Hyper.join_ranges (mid := 258) (Hyper.join_ranges (mid := 246) entry240 (Hyper.join_ranges (mid := 252) entry246 entry252)) (Hyper.join_ranges (mid := 270) (Hyper.join_ranges (mid := 264) entry258 entry264) (Hyper.join_ranges (mid := 276) entry270 entry276))) (Hyper.join_ranges (mid := 300) (Hyper.join_ranges (mid := 288) entry282 (Hyper.join_ranges (mid := 294) entry288 entry294)) (Hyper.join_ranges (mid := 312) (Hyper.join_ranges (mid := 306) entry300 entry306) (Hyper.join_ranges (mid := 318) entry312 entry318)))))) positive

#print axioms done7_593
end ThreeProblems.FCSearch.PairedRows
