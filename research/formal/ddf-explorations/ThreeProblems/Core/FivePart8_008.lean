import Core.FiveTests

namespace ThreeProblems.FiveOrder

set_option maxHeartbeats 1000000000
set_option maxRecDepth 16384

private theorem piece0 : Span (fun i => test8 i = true) 16384 16432 :=
  checked (p := test8) (lo := 16384) (len := 48) (by decide +kernel)

private theorem piece1 : Span (fun i => test8 i = true) 16432 16480 :=
  checked (p := test8) (lo := 16432) (len := 48) (by decide +kernel)

private theorem piece2 : Span (fun i => test8 i = true) 16480 16528 :=
  checked (p := test8) (lo := 16480) (len := 48) (by decide +kernel)

private theorem piece3 : Span (fun i => test8 i = true) 16528 16576 :=
  checked (p := test8) (lo := 16528) (len := 48) (by decide +kernel)

private theorem piece4 : Span (fun i => test8 i = true) 16576 16624 :=
  checked (p := test8) (lo := 16576) (len := 48) (by decide +kernel)

private theorem piece5 : Span (fun i => test8 i = true) 16624 16672 :=
  checked (p := test8) (lo := 16624) (len := 48) (by decide +kernel)

private theorem piece6 : Span (fun i => test8 i = true) 16672 16720 :=
  checked (p := test8) (lo := 16672) (len := 48) (by decide +kernel)

private theorem piece7 : Span (fun i => test8 i = true) 16720 16768 :=
  checked (p := test8) (lo := 16720) (len := 48) (by decide +kernel)

private theorem piece8 : Span (fun i => test8 i = true) 16768 16816 :=
  checked (p := test8) (lo := 16768) (len := 48) (by decide +kernel)

private theorem piece9 : Span (fun i => test8 i = true) 16816 16864 :=
  checked (p := test8) (lo := 16816) (len := 48) (by decide +kernel)

private theorem piece10 : Span (fun i => test8 i = true) 16864 16912 :=
  checked (p := test8) (lo := 16864) (len := 48) (by decide +kernel)

private theorem piece11 : Span (fun i => test8 i = true) 16912 16960 :=
  checked (p := test8) (lo := 16912) (len := 48) (by decide +kernel)

private theorem piece12 : Span (fun i => test8 i = true) 16960 16999 :=
  checked (p := test8) (lo := 16960) (len := 39) (by decide +kernel)

theorem rows8_008 : Span (fun i => test8 i = true) 16384 16999 :=
  (join (mid := 16672) (join (mid := 16528) (join (mid := 16432) piece0 (join (mid := 16480) piece1 piece2)) (join (mid := 16576) piece3 (join (mid := 16624) piece4 piece5))) (join (mid := 16816) (join (mid := 16720) piece6 (join (mid := 16768) piece7 piece8)) (join (mid := 16912) (join (mid := 16864) piece9 piece10) (join (mid := 16960) piece11 piece12))))

end ThreeProblems.FiveOrder
