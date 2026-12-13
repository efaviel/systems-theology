import Core.FiveTests

namespace ThreeProblems.FiveOrder

set_option maxHeartbeats 1000000000
set_option maxRecDepth 16384

private theorem piece0 : Span (fun i => test8 i = true) 2048 2096 :=
  checked (p := test8) (lo := 2048) (len := 48) (by decide +kernel)

private theorem piece1 : Span (fun i => test8 i = true) 2096 2144 :=
  checked (p := test8) (lo := 2096) (len := 48) (by decide +kernel)

private theorem piece2 : Span (fun i => test8 i = true) 2144 2192 :=
  checked (p := test8) (lo := 2144) (len := 48) (by decide +kernel)

private theorem piece3 : Span (fun i => test8 i = true) 2192 2240 :=
  checked (p := test8) (lo := 2192) (len := 48) (by decide +kernel)

private theorem piece4 : Span (fun i => test8 i = true) 2240 2288 :=
  checked (p := test8) (lo := 2240) (len := 48) (by decide +kernel)

private theorem piece5 : Span (fun i => test8 i = true) 2288 2336 :=
  checked (p := test8) (lo := 2288) (len := 48) (by decide +kernel)

private theorem piece6 : Span (fun i => test8 i = true) 2336 2384 :=
  checked (p := test8) (lo := 2336) (len := 48) (by decide +kernel)

private theorem piece7 : Span (fun i => test8 i = true) 2384 2432 :=
  checked (p := test8) (lo := 2384) (len := 48) (by decide +kernel)

private theorem piece8 : Span (fun i => test8 i = true) 2432 2480 :=
  checked (p := test8) (lo := 2432) (len := 48) (by decide +kernel)

private theorem piece9 : Span (fun i => test8 i = true) 2480 2528 :=
  checked (p := test8) (lo := 2480) (len := 48) (by decide +kernel)

private theorem piece10 : Span (fun i => test8 i = true) 2528 2576 :=
  checked (p := test8) (lo := 2528) (len := 48) (by decide +kernel)

private theorem piece11 : Span (fun i => test8 i = true) 2576 2624 :=
  checked (p := test8) (lo := 2576) (len := 48) (by decide +kernel)

private theorem piece12 : Span (fun i => test8 i = true) 2624 2672 :=
  checked (p := test8) (lo := 2624) (len := 48) (by decide +kernel)

private theorem piece13 : Span (fun i => test8 i = true) 2672 2720 :=
  checked (p := test8) (lo := 2672) (len := 48) (by decide +kernel)

private theorem piece14 : Span (fun i => test8 i = true) 2720 2768 :=
  checked (p := test8) (lo := 2720) (len := 48) (by decide +kernel)

private theorem piece15 : Span (fun i => test8 i = true) 2768 2816 :=
  checked (p := test8) (lo := 2768) (len := 48) (by decide +kernel)

private theorem piece16 : Span (fun i => test8 i = true) 2816 2864 :=
  checked (p := test8) (lo := 2816) (len := 48) (by decide +kernel)

private theorem piece17 : Span (fun i => test8 i = true) 2864 2912 :=
  checked (p := test8) (lo := 2864) (len := 48) (by decide +kernel)

private theorem piece18 : Span (fun i => test8 i = true) 2912 2960 :=
  checked (p := test8) (lo := 2912) (len := 48) (by decide +kernel)

private theorem piece19 : Span (fun i => test8 i = true) 2960 3008 :=
  checked (p := test8) (lo := 2960) (len := 48) (by decide +kernel)

private theorem piece20 : Span (fun i => test8 i = true) 3008 3056 :=
  checked (p := test8) (lo := 3008) (len := 48) (by decide +kernel)

private theorem piece21 : Span (fun i => test8 i = true) 3056 3104 :=
  checked (p := test8) (lo := 3056) (len := 48) (by decide +kernel)

private theorem piece22 : Span (fun i => test8 i = true) 3104 3152 :=
  checked (p := test8) (lo := 3104) (len := 48) (by decide +kernel)

private theorem piece23 : Span (fun i => test8 i = true) 3152 3200 :=
  checked (p := test8) (lo := 3152) (len := 48) (by decide +kernel)

private theorem piece24 : Span (fun i => test8 i = true) 3200 3248 :=
  checked (p := test8) (lo := 3200) (len := 48) (by decide +kernel)

private theorem piece25 : Span (fun i => test8 i = true) 3248 3296 :=
  checked (p := test8) (lo := 3248) (len := 48) (by decide +kernel)

private theorem piece26 : Span (fun i => test8 i = true) 3296 3344 :=
  checked (p := test8) (lo := 3296) (len := 48) (by decide +kernel)

private theorem piece27 : Span (fun i => test8 i = true) 3344 3392 :=
  checked (p := test8) (lo := 3344) (len := 48) (by decide +kernel)

private theorem piece28 : Span (fun i => test8 i = true) 3392 3440 :=
  checked (p := test8) (lo := 3392) (len := 48) (by decide +kernel)

private theorem piece29 : Span (fun i => test8 i = true) 3440 3488 :=
  checked (p := test8) (lo := 3440) (len := 48) (by decide +kernel)

private theorem piece30 : Span (fun i => test8 i = true) 3488 3536 :=
  checked (p := test8) (lo := 3488) (len := 48) (by decide +kernel)

private theorem piece31 : Span (fun i => test8 i = true) 3536 3584 :=
  checked (p := test8) (lo := 3536) (len := 48) (by decide +kernel)

private theorem piece32 : Span (fun i => test8 i = true) 3584 3632 :=
  checked (p := test8) (lo := 3584) (len := 48) (by decide +kernel)

private theorem piece33 : Span (fun i => test8 i = true) 3632 3680 :=
  checked (p := test8) (lo := 3632) (len := 48) (by decide +kernel)

private theorem piece34 : Span (fun i => test8 i = true) 3680 3728 :=
  checked (p := test8) (lo := 3680) (len := 48) (by decide +kernel)

private theorem piece35 : Span (fun i => test8 i = true) 3728 3776 :=
  checked (p := test8) (lo := 3728) (len := 48) (by decide +kernel)

private theorem piece36 : Span (fun i => test8 i = true) 3776 3824 :=
  checked (p := test8) (lo := 3776) (len := 48) (by decide +kernel)

private theorem piece37 : Span (fun i => test8 i = true) 3824 3872 :=
  checked (p := test8) (lo := 3824) (len := 48) (by decide +kernel)

private theorem piece38 : Span (fun i => test8 i = true) 3872 3920 :=
  checked (p := test8) (lo := 3872) (len := 48) (by decide +kernel)

private theorem piece39 : Span (fun i => test8 i = true) 3920 3968 :=
  checked (p := test8) (lo := 3920) (len := 48) (by decide +kernel)

private theorem piece40 : Span (fun i => test8 i = true) 3968 4016 :=
  checked (p := test8) (lo := 3968) (len := 48) (by decide +kernel)

private theorem piece41 : Span (fun i => test8 i = true) 4016 4064 :=
  checked (p := test8) (lo := 4016) (len := 48) (by decide +kernel)

private theorem piece42 : Span (fun i => test8 i = true) 4064 4096 :=
  checked (p := test8) (lo := 4064) (len := 32) (by decide +kernel)

theorem rows8_001 : Span (fun i => test8 i = true) 2048 4096 :=
  (join (mid := 3056) (join (mid := 2528) (join (mid := 2288) (join (mid := 2144) (join (mid := 2096) piece0 piece1) (join (mid := 2192) piece2 (join (mid := 2240) piece3 piece4))) (join (mid := 2384) (join (mid := 2336) piece5 piece6) (join (mid := 2432) piece7 (join (mid := 2480) piece8 piece9)))) (join (mid := 2768) (join (mid := 2624) (join (mid := 2576) piece10 piece11) (join (mid := 2672) piece12 (join (mid := 2720) piece13 piece14))) (join (mid := 2912) (join (mid := 2816) piece15 (join (mid := 2864) piece16 piece17)) (join (mid := 2960) piece18 (join (mid := 3008) piece19 piece20))))) (join (mid := 3584) (join (mid := 3296) (join (mid := 3152) (join (mid := 3104) piece21 piece22) (join (mid := 3200) piece23 (join (mid := 3248) piece24 piece25))) (join (mid := 3440) (join (mid := 3344) piece26 (join (mid := 3392) piece27 piece28)) (join (mid := 3488) piece29 (join (mid := 3536) piece30 piece31)))) (join (mid := 3824) (join (mid := 3680) (join (mid := 3632) piece32 piece33) (join (mid := 3728) piece34 (join (mid := 3776) piece35 piece36))) (join (mid := 3968) (join (mid := 3872) piece37 (join (mid := 3920) piece38 piece39)) (join (mid := 4016) piece40 (join (mid := 4064) piece41 piece42))))))

end ThreeProblems.FiveOrder
