import Core.FiveTests

namespace ThreeProblems.FiveOrder

set_option maxHeartbeats 1000000000
set_option maxRecDepth 16384

private theorem piece0 : Span (fun i => test9 i = true) 0 48 :=
  checked (p := test9) (lo := 0) (len := 48) (by decide +kernel)

private theorem piece1 : Span (fun i => test9 i = true) 48 96 :=
  checked (p := test9) (lo := 48) (len := 48) (by decide +kernel)

private theorem piece2 : Span (fun i => test9 i = true) 96 144 :=
  checked (p := test9) (lo := 96) (len := 48) (by decide +kernel)

private theorem piece3 : Span (fun i => test9 i = true) 144 192 :=
  checked (p := test9) (lo := 144) (len := 48) (by decide +kernel)

private theorem piece4 : Span (fun i => test9 i = true) 192 240 :=
  checked (p := test9) (lo := 192) (len := 48) (by decide +kernel)

private theorem piece5 : Span (fun i => test9 i = true) 240 288 :=
  checked (p := test9) (lo := 240) (len := 48) (by decide +kernel)

private theorem piece6 : Span (fun i => test9 i = true) 288 336 :=
  checked (p := test9) (lo := 288) (len := 48) (by decide +kernel)

private theorem piece7 : Span (fun i => test9 i = true) 336 384 :=
  checked (p := test9) (lo := 336) (len := 48) (by decide +kernel)

private theorem piece8 : Span (fun i => test9 i = true) 384 432 :=
  checked (p := test9) (lo := 384) (len := 48) (by decide +kernel)

private theorem piece9 : Span (fun i => test9 i = true) 432 480 :=
  checked (p := test9) (lo := 432) (len := 48) (by decide +kernel)

private theorem piece10 : Span (fun i => test9 i = true) 480 528 :=
  checked (p := test9) (lo := 480) (len := 48) (by decide +kernel)

private theorem piece11 : Span (fun i => test9 i = true) 528 576 :=
  checked (p := test9) (lo := 528) (len := 48) (by decide +kernel)

private theorem piece12 : Span (fun i => test9 i = true) 576 624 :=
  checked (p := test9) (lo := 576) (len := 48) (by decide +kernel)

private theorem piece13 : Span (fun i => test9 i = true) 624 672 :=
  checked (p := test9) (lo := 624) (len := 48) (by decide +kernel)

private theorem piece14 : Span (fun i => test9 i = true) 672 720 :=
  checked (p := test9) (lo := 672) (len := 48) (by decide +kernel)

private theorem piece15 : Span (fun i => test9 i = true) 720 768 :=
  checked (p := test9) (lo := 720) (len := 48) (by decide +kernel)

private theorem piece16 : Span (fun i => test9 i = true) 768 816 :=
  checked (p := test9) (lo := 768) (len := 48) (by decide +kernel)

private theorem piece17 : Span (fun i => test9 i = true) 816 864 :=
  checked (p := test9) (lo := 816) (len := 48) (by decide +kernel)

private theorem piece18 : Span (fun i => test9 i = true) 864 912 :=
  checked (p := test9) (lo := 864) (len := 48) (by decide +kernel)

private theorem piece19 : Span (fun i => test9 i = true) 912 960 :=
  checked (p := test9) (lo := 912) (len := 48) (by decide +kernel)

private theorem piece20 : Span (fun i => test9 i = true) 960 1008 :=
  checked (p := test9) (lo := 960) (len := 48) (by decide +kernel)

private theorem piece21 : Span (fun i => test9 i = true) 1008 1056 :=
  checked (p := test9) (lo := 1008) (len := 48) (by decide +kernel)

private theorem piece22 : Span (fun i => test9 i = true) 1056 1104 :=
  checked (p := test9) (lo := 1056) (len := 48) (by decide +kernel)

private theorem piece23 : Span (fun i => test9 i = true) 1104 1152 :=
  checked (p := test9) (lo := 1104) (len := 48) (by decide +kernel)

private theorem piece24 : Span (fun i => test9 i = true) 1152 1200 :=
  checked (p := test9) (lo := 1152) (len := 48) (by decide +kernel)

private theorem piece25 : Span (fun i => test9 i = true) 1200 1248 :=
  checked (p := test9) (lo := 1200) (len := 48) (by decide +kernel)

private theorem piece26 : Span (fun i => test9 i = true) 1248 1296 :=
  checked (p := test9) (lo := 1248) (len := 48) (by decide +kernel)

private theorem piece27 : Span (fun i => test9 i = true) 1296 1344 :=
  checked (p := test9) (lo := 1296) (len := 48) (by decide +kernel)

private theorem piece28 : Span (fun i => test9 i = true) 1344 1392 :=
  checked (p := test9) (lo := 1344) (len := 48) (by decide +kernel)

private theorem piece29 : Span (fun i => test9 i = true) 1392 1440 :=
  checked (p := test9) (lo := 1392) (len := 48) (by decide +kernel)

private theorem piece30 : Span (fun i => test9 i = true) 1440 1488 :=
  checked (p := test9) (lo := 1440) (len := 48) (by decide +kernel)

private theorem piece31 : Span (fun i => test9 i = true) 1488 1536 :=
  checked (p := test9) (lo := 1488) (len := 48) (by decide +kernel)

private theorem piece32 : Span (fun i => test9 i = true) 1536 1584 :=
  checked (p := test9) (lo := 1536) (len := 48) (by decide +kernel)

private theorem piece33 : Span (fun i => test9 i = true) 1584 1632 :=
  checked (p := test9) (lo := 1584) (len := 48) (by decide +kernel)

private theorem piece34 : Span (fun i => test9 i = true) 1632 1680 :=
  checked (p := test9) (lo := 1632) (len := 48) (by decide +kernel)

private theorem piece35 : Span (fun i => test9 i = true) 1680 1728 :=
  checked (p := test9) (lo := 1680) (len := 48) (by decide +kernel)

private theorem piece36 : Span (fun i => test9 i = true) 1728 1776 :=
  checked (p := test9) (lo := 1728) (len := 48) (by decide +kernel)

private theorem piece37 : Span (fun i => test9 i = true) 1776 1824 :=
  checked (p := test9) (lo := 1776) (len := 48) (by decide +kernel)

private theorem piece38 : Span (fun i => test9 i = true) 1824 1872 :=
  checked (p := test9) (lo := 1824) (len := 48) (by decide +kernel)

private theorem piece39 : Span (fun i => test9 i = true) 1872 1920 :=
  checked (p := test9) (lo := 1872) (len := 48) (by decide +kernel)

private theorem piece40 : Span (fun i => test9 i = true) 1920 1968 :=
  checked (p := test9) (lo := 1920) (len := 48) (by decide +kernel)

private theorem piece41 : Span (fun i => test9 i = true) 1968 2016 :=
  checked (p := test9) (lo := 1968) (len := 48) (by decide +kernel)

private theorem piece42 : Span (fun i => test9 i = true) 2016 2048 :=
  checked (p := test9) (lo := 2016) (len := 32) (by decide +kernel)

theorem rows9_000 : Span (fun i => test9 i = true) 0 2048 :=
  (join (mid := 1008) (join (mid := 480) (join (mid := 240) (join (mid := 96) (join (mid := 48) piece0 piece1) (join (mid := 144) piece2 (join (mid := 192) piece3 piece4))) (join (mid := 336) (join (mid := 288) piece5 piece6) (join (mid := 384) piece7 (join (mid := 432) piece8 piece9)))) (join (mid := 720) (join (mid := 576) (join (mid := 528) piece10 piece11) (join (mid := 624) piece12 (join (mid := 672) piece13 piece14))) (join (mid := 864) (join (mid := 768) piece15 (join (mid := 816) piece16 piece17)) (join (mid := 912) piece18 (join (mid := 960) piece19 piece20))))) (join (mid := 1536) (join (mid := 1248) (join (mid := 1104) (join (mid := 1056) piece21 piece22) (join (mid := 1152) piece23 (join (mid := 1200) piece24 piece25))) (join (mid := 1392) (join (mid := 1296) piece26 (join (mid := 1344) piece27 piece28)) (join (mid := 1440) piece29 (join (mid := 1488) piece30 piece31)))) (join (mid := 1776) (join (mid := 1632) (join (mid := 1584) piece32 piece33) (join (mid := 1680) piece34 (join (mid := 1728) piece35 piece36))) (join (mid := 1920) (join (mid := 1824) piece37 (join (mid := 1872) piece38 piece39)) (join (mid := 1968) piece40 (join (mid := 2016) piece41 piece42))))))

end ThreeProblems.FiveOrder
