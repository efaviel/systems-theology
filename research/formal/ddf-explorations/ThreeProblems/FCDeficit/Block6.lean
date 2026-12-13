import FCDeficit.Dispatch

/-! Kernel replay of normalized pair indices from 6144 through 7167. -/

namespace ThreeProblems.FCDeficit.Block6

open Dispatch
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem r6144 : window 6144 32 = true := by decide +kernel

private theorem r6176 : window 6176 32 = true := by decide +kernel

private theorem r6208 : window 6208 32 = true := by decide +kernel

private theorem r6240 : window 6240 32 = true := by decide +kernel

private theorem r6272 : window 6272 32 = true := by decide +kernel

private theorem r6304 : window 6304 32 = true := by decide +kernel

private theorem r6336 : window 6336 32 = true := by decide +kernel

private theorem r6368 : window 6368 32 = true := by decide +kernel

private theorem r6400 : window 6400 32 = true := by decide +kernel

private theorem r6432 : window 6432 32 = true := by decide +kernel

private theorem r6464 : window 6464 32 = true := by decide +kernel

private theorem r6496 : window 6496 32 = true := by decide +kernel

private theorem r6528 : window 6528 32 = true := by decide +kernel

private theorem r6560 : window 6560 32 = true := by decide +kernel

private theorem r6592 : window 6592 32 = true := by decide +kernel

private theorem r6624 : window 6624 32 = true := by decide +kernel

private theorem r6656 : window 6656 32 = true := by decide +kernel

private theorem r6688 : window 6688 32 = true := by decide +kernel

private theorem r6720 : window 6720 32 = true := by decide +kernel

private theorem r6752 : window 6752 32 = true := by decide +kernel

private theorem r6784 : window 6784 32 = true := by decide +kernel

private theorem r6816 : window 6816 32 = true := by decide +kernel

private theorem r6848 : window 6848 32 = true := by decide +kernel

private theorem r6880 : window 6880 32 = true := by decide +kernel

private theorem r6912 : window 6912 32 = true := by decide +kernel

private theorem r6944 : window 6944 19 = true := by decide +kernel

private theorem r6963 : window 6963 1 = true :=
  one_window (from_state (left:=6) (v:=⟨0,0,2,3,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r6964 : window 6964 32 = true := by decide +kernel

private theorem r6996 : window 6996 32 = true := by decide +kernel

private theorem r7028 : window 7028 32 = true := by decide +kernel

private theorem r7060 : window 7060 5 = true := by decide +kernel

private theorem r7065 : window 7065 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7066 : window 7066 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7067 : window 7067 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7068 : window 7068 3 = true := by decide +kernel

private theorem r7071 : window 7071 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7072 : window 7072 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7073 : window 7073 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7074 : window 7074 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,1,1,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7075 : window 7075 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,1,1,1,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7076 : window 7076 3 = true := by decide +kernel

private theorem r7079 : window 7079 1 = true :=
  one_window (from_state (left:=3) (v:=⟨1,1,1,0,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7080 : window 7080 1 = true :=
  one_window (from_state (left:=3) (v:=⟨1,1,1,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7081 : window 7081 10 = true := by decide +kernel

private theorem r7091 : window 7091 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7092 : window 7092 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,1,1,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7093 : window 7093 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7094 : window 7094 2 = true := by decide +kernel

private theorem r7096 : window 7096 1 = true :=
  one_window (from_state (left:=2) (v:=⟨1,1,1,0,0,0,0⟩) (by decide +kernel) (by decide +kernel))

private theorem r7097 : window 7097 32 = true := by decide +kernel

private theorem r7129 : window 7129 32 = true := by decide +kernel

private theorem r7161 : window 7161 7 = true := by decide +kernel

theorem checked : window 6144 1024 = true :=
  (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r6144 (concat_windows r6176 r6208)) (concat_windows r6240 (concat_windows r6272 r6304))) (concat_windows (concat_windows r6336 (concat_windows r6368 r6400)) (concat_windows (concat_windows r6432 r6464) (concat_windows r6496 r6528)))) (concat_windows (concat_windows (concat_windows r6560 (concat_windows r6592 r6624)) (concat_windows r6656 (concat_windows r6688 r6720))) (concat_windows (concat_windows r6752 (concat_windows r6784 r6816)) (concat_windows (concat_windows r6848 r6880) (concat_windows r6912 r6944))))) (concat_windows (concat_windows (concat_windows (concat_windows r6963 (concat_windows r6964 r6996)) (concat_windows r7028 (concat_windows r7060 r7065))) (concat_windows (concat_windows r7066 (concat_windows r7067 r7068)) (concat_windows (concat_windows r7071 r7072) (concat_windows r7073 r7074)))) (concat_windows (concat_windows (concat_windows r7075 (concat_windows r7076 r7079)) (concat_windows r7080 (concat_windows r7081 r7091))) (concat_windows (concat_windows r7092 (concat_windows r7093 r7094)) (concat_windows (concat_windows r7096 r7097) (concat_windows r7129 r7161))))))

#print axioms checked

end ThreeProblems.FCDeficit.Block6
