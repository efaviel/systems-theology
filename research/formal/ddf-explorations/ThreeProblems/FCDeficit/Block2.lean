import FCDeficit.Dispatch

/-! Kernel replay of normalized pair indices from 2048 through 3071. -/

namespace ThreeProblems.FCDeficit.Block2

open Dispatch
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem r2048 : window 2048 32 = true := by decide +kernel

private theorem r2080 : window 2080 32 = true := by decide +kernel

private theorem r2112 : window 2112 32 = true := by decide +kernel

private theorem r2144 : window 2144 32 = true := by decide +kernel

private theorem r2176 : window 2176 32 = true := by decide +kernel

private theorem r2208 : window 2208 32 = true := by decide +kernel

private theorem r2240 : window 2240 32 = true := by decide +kernel

private theorem r2272 : window 2272 32 = true := by decide +kernel

private theorem r2304 : window 2304 32 = true := by decide +kernel

private theorem r2336 : window 2336 32 = true := by decide +kernel

private theorem r2368 : window 2368 32 = true := by decide +kernel

private theorem r2400 : window 2400 32 = true := by decide +kernel

private theorem r2432 : window 2432 32 = true := by decide +kernel

private theorem r2464 : window 2464 32 = true := by decide +kernel

private theorem r2496 : window 2496 32 = true := by decide +kernel

private theorem r2528 : window 2528 32 = true := by decide +kernel

private theorem r2560 : window 2560 32 = true := by decide +kernel

private theorem r2592 : window 2592 32 = true := by decide +kernel

private theorem r2624 : window 2624 32 = true := by decide +kernel

private theorem r2656 : window 2656 32 = true := by decide +kernel

private theorem r2688 : window 2688 32 = true := by decide +kernel

private theorem r2720 : window 2720 32 = true := by decide +kernel

private theorem r2752 : window 2752 32 = true := by decide +kernel

private theorem r2784 : window 2784 32 = true := by decide +kernel

private theorem r2816 : window 2816 32 = true := by decide +kernel

private theorem r2848 : window 2848 32 = true := by decide +kernel

private theorem r2880 : window 2880 32 = true := by decide +kernel

private theorem r2912 : window 2912 32 = true := by decide +kernel

private theorem r2944 : window 2944 32 = true := by decide +kernel

private theorem r2976 : window 2976 32 = true := by decide +kernel

private theorem r3008 : window 3008 32 = true := by decide +kernel

private theorem r3040 : window 3040 32 = true := by decide +kernel

theorem checked : window 2048 1024 = true :=
  (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r2048 r2080) (concat_windows r2112 r2144)) (concat_windows (concat_windows r2176 r2208) (concat_windows r2240 r2272))) (concat_windows (concat_windows (concat_windows r2304 r2336) (concat_windows r2368 r2400)) (concat_windows (concat_windows r2432 r2464) (concat_windows r2496 r2528)))) (concat_windows (concat_windows (concat_windows (concat_windows r2560 r2592) (concat_windows r2624 r2656)) (concat_windows (concat_windows r2688 r2720) (concat_windows r2752 r2784))) (concat_windows (concat_windows (concat_windows r2816 r2848) (concat_windows r2880 r2912)) (concat_windows (concat_windows r2944 r2976) (concat_windows r3008 r3040)))))

#print axioms checked

end ThreeProblems.FCDeficit.Block2
