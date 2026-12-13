import FCDeficit.Dispatch

/-! Kernel replay of normalized pair indices from 3072 through 4095. -/

namespace ThreeProblems.FCDeficit.Block3

open Dispatch
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem r3072 : window 3072 32 = true := by decide +kernel

private theorem r3104 : window 3104 32 = true := by decide +kernel

private theorem r3136 : window 3136 32 = true := by decide +kernel

private theorem r3168 : window 3168 32 = true := by decide +kernel

private theorem r3200 : window 3200 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,2,2,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r3201 : window 3201 2 = true := by decide +kernel

private theorem r3203 : window 3203 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,1,2,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3204 : window 3204 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3205 : window 3205 29 = true := by decide +kernel

private theorem r3234 : window 3234 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r3235 : window 3235 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3236 : window 3236 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r3237 : window 3237 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3238 : window 3238 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,2,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3239 : window 3239 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3240 : window 3240 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,2,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3241 : window 3241 15 = true := by decide +kernel

private theorem r3256 : window 3256 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r3257 : window 3257 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3258 : window 3258 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,0,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r3259 : window 3259 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,2,0,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r3260 : window 3260 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,2,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3261 : window 3261 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,2,2,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r3262 : window 3262 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,2,1,2,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r3263 : window 3263 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,0,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r3264 : window 3264 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,2,2,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r3265 : window 3265 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,2,0,0,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r3266 : window 3266 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,2,0,2,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r3267 : window 3267 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r3268 : window 3268 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,2,2,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r3269 : window 3269 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,2,0,0,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r3270 : window 3270 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,2,0,2,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r3271 : window 3271 14 = true := by decide +kernel

private theorem r3285 : window 3285 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3286 : window 3286 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3287 : window 3287 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r3288 : window 3288 18 = true := by decide +kernel

private theorem r3306 : window 3306 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,1,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3307 : window 3307 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r3308 : window 3308 4 = true := by decide +kernel

private theorem r3312 : window 3312 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r3313 : window 3313 32 = true := by decide +kernel

private theorem r3345 : window 3345 32 = true := by decide +kernel

private theorem r3377 : window 3377 32 = true := by decide +kernel

private theorem r3409 : window 3409 32 = true := by decide +kernel

private theorem r3441 : window 3441 32 = true := by decide +kernel

private theorem r3473 : window 3473 32 = true := by decide +kernel

private theorem r3505 : window 3505 32 = true := by decide +kernel

private theorem r3537 : window 3537 32 = true := by decide +kernel

private theorem r3569 : window 3569 32 = true := by decide +kernel

private theorem r3601 : window 3601 32 = true := by decide +kernel

private theorem r3633 : window 3633 32 = true := by decide +kernel

private theorem r3665 : window 3665 32 = true := by decide +kernel

private theorem r3697 : window 3697 32 = true := by decide +kernel

private theorem r3729 : window 3729 32 = true := by decide +kernel

private theorem r3761 : window 3761 32 = true := by decide +kernel

private theorem r3793 : window 3793 32 = true := by decide +kernel

private theorem r3825 : window 3825 32 = true := by decide +kernel

private theorem r3857 : window 3857 32 = true := by decide +kernel

private theorem r3889 : window 3889 32 = true := by decide +kernel

private theorem r3921 : window 3921 32 = true := by decide +kernel

private theorem r3953 : window 3953 32 = true := by decide +kernel

private theorem r3985 : window 3985 32 = true := by decide +kernel

private theorem r4017 : window 4017 32 = true := by decide +kernel

private theorem r4049 : window 4049 32 = true := by decide +kernel

private theorem r4081 : window 4081 15 = true := by decide +kernel

theorem checked : window 3072 1024 = true :=
  (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r3072 r3104) (concat_windows r3136 r3168)) (concat_windows (concat_windows r3200 r3201) (concat_windows r3203 r3204))) (concat_windows (concat_windows (concat_windows r3205 r3234) (concat_windows r3235 r3236)) (concat_windows (concat_windows r3237 r3238) (concat_windows r3239 r3240)))) (concat_windows (concat_windows (concat_windows (concat_windows r3241 r3256) (concat_windows r3257 r3258)) (concat_windows (concat_windows r3259 r3260) (concat_windows r3261 r3262))) (concat_windows (concat_windows (concat_windows r3263 r3264) (concat_windows r3265 r3266)) (concat_windows (concat_windows r3267 r3268) (concat_windows r3269 (concat_windows r3270 r3271)))))) (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r3285 r3286) (concat_windows r3287 r3288)) (concat_windows (concat_windows r3306 r3307) (concat_windows r3308 r3312))) (concat_windows (concat_windows (concat_windows r3313 r3345) (concat_windows r3377 r3409)) (concat_windows (concat_windows r3441 r3473) (concat_windows r3505 r3537)))) (concat_windows (concat_windows (concat_windows (concat_windows r3569 r3601) (concat_windows r3633 r3665)) (concat_windows (concat_windows r3697 r3729) (concat_windows r3761 r3793))) (concat_windows (concat_windows (concat_windows r3825 r3857) (concat_windows r3889 r3921)) (concat_windows (concat_windows r3953 r3985) (concat_windows r4017 (concat_windows r4049 r4081)))))))

#print axioms checked

end ThreeProblems.FCDeficit.Block3
