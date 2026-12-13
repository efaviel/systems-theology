import FCDeficit.Dispatch

/-! Kernel replay of normalized pair indices from 4096 through 5119. -/

namespace ThreeProblems.FCDeficit.Block4

open Dispatch
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem r4096 : window 4096 32 = true := by decide +kernel

private theorem r4128 : window 4128 32 = true := by decide +kernel

private theorem r4160 : window 4160 32 = true := by decide +kernel

private theorem r4192 : window 4192 32 = true := by decide +kernel

private theorem r4224 : window 4224 32 = true := by decide +kernel

private theorem r4256 : window 4256 32 = true := by decide +kernel

private theorem r4288 : window 4288 32 = true := by decide +kernel

private theorem r4320 : window 4320 32 = true := by decide +kernel

private theorem r4352 : window 4352 32 = true := by decide +kernel

private theorem r4384 : window 4384 32 = true := by decide +kernel

private theorem r4416 : window 4416 32 = true := by decide +kernel

private theorem r4448 : window 4448 32 = true := by decide +kernel

private theorem r4480 : window 4480 32 = true := by decide +kernel

private theorem r4512 : window 4512 32 = true := by decide +kernel

private theorem r4544 : window 4544 32 = true := by decide +kernel

private theorem r4576 : window 4576 32 = true := by decide +kernel

private theorem r4608 : window 4608 32 = true := by decide +kernel

private theorem r4640 : window 4640 32 = true := by decide +kernel

private theorem r4672 : window 4672 32 = true := by decide +kernel

private theorem r4704 : window 4704 32 = true := by decide +kernel

private theorem r4736 : window 4736 32 = true := by decide +kernel

private theorem r4768 : window 4768 32 = true := by decide +kernel

private theorem r4800 : window 4800 32 = true := by decide +kernel

private theorem r4832 : window 4832 32 = true := by decide +kernel

private theorem r4864 : window 4864 32 = true := by decide +kernel

private theorem r4896 : window 4896 32 = true := by decide +kernel

private theorem r4928 : window 4928 32 = true := by decide +kernel

private theorem r4960 : window 4960 32 = true := by decide +kernel

private theorem r4992 : window 4992 32 = true := by decide +kernel

private theorem r5024 : window 5024 32 = true := by decide +kernel

private theorem r5056 : window 5056 32 = true := by decide +kernel

private theorem r5088 : window 5088 32 = true := by decide +kernel

theorem checked : window 4096 1024 = true :=
  (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r4096 r4128) (concat_windows r4160 r4192)) (concat_windows (concat_windows r4224 r4256) (concat_windows r4288 r4320))) (concat_windows (concat_windows (concat_windows r4352 r4384) (concat_windows r4416 r4448)) (concat_windows (concat_windows r4480 r4512) (concat_windows r4544 r4576)))) (concat_windows (concat_windows (concat_windows (concat_windows r4608 r4640) (concat_windows r4672 r4704)) (concat_windows (concat_windows r4736 r4768) (concat_windows r4800 r4832))) (concat_windows (concat_windows (concat_windows r4864 r4896) (concat_windows r4928 r4960)) (concat_windows (concat_windows r4992 r5024) (concat_windows r5056 r5088)))))

#print axioms checked

end ThreeProblems.FCDeficit.Block4
