import FCDeficit.Dispatch

/-! Kernel replay of normalized pair indices from 7168 through 7954. -/

namespace ThreeProblems.FCDeficit.Block7

open Dispatch
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem r7168 : window 7168 32 = true := by decide +kernel

private theorem r7200 : window 7200 32 = true := by decide +kernel

private theorem r7232 : window 7232 32 = true := by decide +kernel

private theorem r7264 : window 7264 32 = true := by decide +kernel

private theorem r7296 : window 7296 32 = true := by decide +kernel

private theorem r7328 : window 7328 32 = true := by decide +kernel

private theorem r7360 : window 7360 32 = true := by decide +kernel

private theorem r7392 : window 7392 32 = true := by decide +kernel

private theorem r7424 : window 7424 32 = true := by decide +kernel

private theorem r7456 : window 7456 32 = true := by decide +kernel

private theorem r7488 : window 7488 32 = true := by decide +kernel

private theorem r7520 : window 7520 32 = true := by decide +kernel

private theorem r7552 : window 7552 32 = true := by decide +kernel

private theorem r7584 : window 7584 32 = true := by decide +kernel

private theorem r7616 : window 7616 32 = true := by decide +kernel

private theorem r7648 : window 7648 32 = true := by decide +kernel

private theorem r7680 : window 7680 5 = true := by decide +kernel

private theorem r7685 : window 7685 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7686 : window 7686 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7687 : window 7687 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7688 : window 7688 3 = true := by decide +kernel

private theorem r7691 : window 7691 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,0,0⟩) (by decide +kernel) (by decide +kernel))

private theorem r7692 : window 7692 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7693 : window 7693 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7694 : window 7694 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7695 : window 7695 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7696 : window 7696 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7697 : window 7697 4 = true := by decide +kernel

private theorem r7701 : window 7701 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7702 : window 7702 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7703 : window 7703 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7704 : window 7704 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7705 : window 7705 32 = true := by decide +kernel

private theorem r7737 : window 7737 2 = true := by decide +kernel

private theorem r7739 : window 7739 1 = true :=
  one_window (from_state (left:=1) (v:=⟨0,0,0,0,0,0,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7740 : window 7740 1 = true :=
  one_window (from_state (left:=1) (v:=⟨0,0,0,0,0,0,0⟩) (by decide +kernel) (by decide +kernel))

private theorem r7741 : window 7741 1 = true :=
  one_window (from_state (left:=1) (v:=⟨0,0,0,0,0,0,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7742 : window 7742 1 = true :=
  one_window (from_state (left:=1) (v:=⟨0,0,0,0,0,0,0⟩) (by decide +kernel) (by decide +kernel))

private theorem r7743 : window 7743 1 = true := by decide +kernel

private theorem r7744 : window 7744 1 = true :=
  one_window (from_state (left:=1) (v:=⟨0,0,0,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7745 : window 7745 1 = true :=
  one_window (from_state (left:=1) (v:=⟨0,0,0,0,0,0,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7746 : window 7746 1 = true :=
  one_window (from_state (left:=1) (v:=⟨0,0,0,0,0,0,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7747 : window 7747 32 = true := by decide +kernel

private theorem r7779 : window 7779 32 = true := by decide +kernel

private theorem r7811 : window 7811 10 = true := by decide +kernel

private theorem r7821 : window 7821 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7822 : window 7822 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r7823 : window 7823 32 = true := by decide +kernel

private theorem r7855 : window 7855 6 = true := by decide +kernel

private theorem r7861 : window 7861 1 = true :=
  one_window (from_state (left:=1) (v:=⟨0,0,0,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7862 : window 7862 32 = true := by decide +kernel

private theorem r7894 : window 7894 17 = true := by decide +kernel

private theorem r7911 : window 7911 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,2,2,0⟩) (by decide +kernel) (by decide +kernel))

private theorem r7912 : window 7912 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7913 : window 7913 26 = true := by decide +kernel

private theorem r7939 : window 7939 1 = true :=
  one_window (from_state (left:=1) (v:=⟨0,0,0,0,0,0,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7940 : window 7940 1 = true :=
  one_window (from_state (left:=1) (v:=⟨0,0,0,0,0,0,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r7941 : window 7941 14 = true := by decide +kernel

theorem checked : window 7168 787 = true :=
  (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r7168 (concat_windows r7200 r7232)) (concat_windows (concat_windows r7264 r7296) (concat_windows r7328 r7360))) (concat_windows (concat_windows r7392 (concat_windows r7424 r7456)) (concat_windows (concat_windows r7488 r7520) (concat_windows r7552 r7584)))) (concat_windows (concat_windows (concat_windows r7616 (concat_windows r7648 r7680)) (concat_windows (concat_windows r7685 r7686) (concat_windows r7687 r7688))) (concat_windows (concat_windows (concat_windows r7691 r7692) (concat_windows r7693 r7694)) (concat_windows (concat_windows r7695 r7696) (concat_windows r7697 r7701))))) (concat_windows (concat_windows (concat_windows (concat_windows r7702 (concat_windows r7703 r7704)) (concat_windows (concat_windows r7705 r7737) (concat_windows r7739 r7740))) (concat_windows (concat_windows r7741 (concat_windows r7742 r7743)) (concat_windows (concat_windows r7744 r7745) (concat_windows r7746 r7747)))) (concat_windows (concat_windows (concat_windows r7779 (concat_windows r7811 r7821)) (concat_windows (concat_windows r7822 r7823) (concat_windows r7855 r7861))) (concat_windows (concat_windows (concat_windows r7862 r7894) (concat_windows r7911 r7912)) (concat_windows (concat_windows r7913 r7939) (concat_windows r7940 r7941))))))

#print axioms checked

end ThreeProblems.FCDeficit.Block7
