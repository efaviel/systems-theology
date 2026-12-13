import Core.FiveTests

namespace ThreeProblems.FiveOrder

set_option maxHeartbeats 1000000000
set_option maxRecDepth 16384

private theorem piece0 : Span (fun i => test9 i = true) 182272 182320 :=
  checked (p := test9) (lo := 182272) (len := 48) (by decide +kernel)

private theorem piece1 : Span (fun i => test9 i = true) 182320 182368 :=
  checked (p := test9) (lo := 182320) (len := 48) (by decide +kernel)

private theorem piece2 : Span (fun i => test9 i = true) 182368 182416 :=
  checked (p := test9) (lo := 182368) (len := 48) (by decide +kernel)

private theorem piece3 : Span (fun i => test9 i = true) 182416 182464 :=
  checked (p := test9) (lo := 182416) (len := 48) (by decide +kernel)

private theorem piece4 : Span (fun i => test9 i = true) 182464 182512 :=
  checked (p := test9) (lo := 182464) (len := 48) (by decide +kernel)

private theorem piece5 : Span (fun i => test9 i = true) 182512 182560 :=
  checked (p := test9) (lo := 182512) (len := 48) (by decide +kernel)

private theorem piece6 : Span (fun i => test9 i = true) 182560 182608 :=
  checked (p := test9) (lo := 182560) (len := 48) (by decide +kernel)

private theorem piece7 : Span (fun i => test9 i = true) 182608 182656 :=
  checked (p := test9) (lo := 182608) (len := 48) (by decide +kernel)

private theorem piece8 : Span (fun i => test9 i = true) 182656 182704 :=
  checked (p := test9) (lo := 182656) (len := 48) (by decide +kernel)

private theorem piece9 : Span (fun i => test9 i = true) 182704 182752 :=
  checked (p := test9) (lo := 182704) (len := 48) (by decide +kernel)

private theorem piece10 : Span (fun i => test9 i = true) 182752 182800 :=
  checked (p := test9) (lo := 182752) (len := 48) (by decide +kernel)

private theorem piece11 : Span (fun i => test9 i = true) 182800 182848 :=
  checked (p := test9) (lo := 182800) (len := 48) (by decide +kernel)

private theorem piece12 : Span (fun i => test9 i = true) 182848 182896 :=
  checked (p := test9) (lo := 182848) (len := 48) (by decide +kernel)

private theorem piece13 : Span (fun i => test9 i = true) 182896 182944 :=
  checked (p := test9) (lo := 182896) (len := 48) (by decide +kernel)

private theorem piece14 : Span (fun i => test9 i = true) 182944 182992 :=
  checked (p := test9) (lo := 182944) (len := 48) (by decide +kernel)

private theorem piece15 : Span (fun i => test9 i = true) 182992 183040 :=
  checked (p := test9) (lo := 182992) (len := 48) (by decide +kernel)

private theorem piece16 : Span (fun i => test9 i = true) 183040 183088 :=
  checked (p := test9) (lo := 183040) (len := 48) (by decide +kernel)

private theorem piece17 : Span (fun i => test9 i = true) 183088 183136 :=
  checked (p := test9) (lo := 183088) (len := 48) (by decide +kernel)

private theorem piece18 : Span (fun i => test9 i = true) 183136 183184 :=
  checked (p := test9) (lo := 183136) (len := 48) (by decide +kernel)

private theorem piece19 : Span (fun i => test9 i = true) 183184 183231 :=
  checked (p := test9) (lo := 183184) (len := 47) (by decide +kernel)

theorem rows9_089 : Span (fun i => test9 i = true) 182272 183231 :=
  (join (mid := 182752) (join (mid := 182512) (join (mid := 182368) (join (mid := 182320) piece0 piece1) (join (mid := 182416) piece2 (join (mid := 182464) piece3 piece4))) (join (mid := 182608) (join (mid := 182560) piece5 piece6) (join (mid := 182656) piece7 (join (mid := 182704) piece8 piece9)))) (join (mid := 182992) (join (mid := 182848) (join (mid := 182800) piece10 piece11) (join (mid := 182896) piece12 (join (mid := 182944) piece13 piece14))) (join (mid := 183088) (join (mid := 183040) piece15 piece16) (join (mid := 183136) piece17 (join (mid := 183184) piece18 piece19)))))

end ThreeProblems.FiveOrder
