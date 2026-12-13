import FCDeficit.Dispatch

/-! Kernel replay of normalized pair indices from 1024 through 2047. -/

namespace ThreeProblems.FCDeficit.Block1

open Dispatch
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem r1024 : window 1024 11 = true := by decide +kernel

private theorem r1035 : window 1035 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r1036 : window 1036 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1037 : window 1037 5 = true := by decide +kernel

private theorem r1042 : window 1042 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r1043 : window 1043 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1044 : window 1044 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r1045 : window 1045 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1046 : window 1046 32 = true := by decide +kernel

private theorem r1078 : window 1078 32 = true := by decide +kernel

private theorem r1110 : window 1110 23 = true := by decide +kernel

private theorem r1133 : window 1133 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,2,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1134 : window 1134 2 = true := by decide +kernel

private theorem r1136 : window 1136 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1137 : window 1137 28 = true := by decide +kernel

private theorem r1165 : window 1165 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,0,1,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1166 : window 1166 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,0,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r1167 : window 1167 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,0,2,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r1168 : window 1168 2 = true := by decide +kernel

private theorem r1170 : window 1170 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,1,3,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1171 : window 1171 8 = true := by decide +kernel

private theorem r1179 : window 1179 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1180 : window 1180 2 = true := by decide +kernel

private theorem r1182 : window 1182 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1183 : window 1183 32 = true := by decide +kernel

private theorem r1215 : window 1215 32 = true := by decide +kernel

private theorem r1247 : window 1247 32 = true := by decide +kernel

private theorem r1279 : window 1279 32 = true := by decide +kernel

private theorem r1311 : window 1311 32 = true := by decide +kernel

private theorem r1343 : window 1343 32 = true := by decide +kernel

private theorem r1375 : window 1375 32 = true := by decide +kernel

private theorem r1407 : window 1407 32 = true := by decide +kernel

private theorem r1439 : window 1439 32 = true := by decide +kernel

private theorem r1471 : window 1471 32 = true := by decide +kernel

private theorem r1503 : window 1503 32 = true := by decide +kernel

private theorem r1535 : window 1535 32 = true := by decide +kernel

private theorem r1567 : window 1567 32 = true := by decide +kernel

private theorem r1599 : window 1599 32 = true := by decide +kernel

private theorem r1631 : window 1631 32 = true := by decide +kernel

private theorem r1663 : window 1663 32 = true := by decide +kernel

private theorem r1695 : window 1695 32 = true := by decide +kernel

private theorem r1727 : window 1727 32 = true := by decide +kernel

private theorem r1759 : window 1759 32 = true := by decide +kernel

private theorem r1791 : window 1791 32 = true := by decide +kernel

private theorem r1823 : window 1823 32 = true := by decide +kernel

private theorem r1855 : window 1855 32 = true := by decide +kernel

private theorem r1887 : window 1887 32 = true := by decide +kernel

private theorem r1919 : window 1919 24 = true := by decide +kernel

private theorem r1943 : window 1943 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,1,3,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r1944 : window 1944 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,1,3,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1945 : window 1945 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,2,2,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r1946 : window 1946 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,2,2,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1947 : window 1947 15 = true := by decide +kernel

private theorem r1962 : window 1962 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,0,3,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r1963 : window 1963 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,0,3,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1964 : window 1964 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,2,1,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r1965 : window 1965 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,2,1,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r1966 : window 1966 32 = true := by decide +kernel

private theorem r1998 : window 1998 32 = true := by decide +kernel

private theorem r2030 : window 2030 18 = true := by decide +kernel

theorem checked : window 1024 1024 = true :=
  (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r1024 (concat_windows r1035 r1036)) (concat_windows (concat_windows r1037 r1042) (concat_windows r1043 r1044))) (concat_windows (concat_windows (concat_windows r1045 r1046) (concat_windows r1078 r1110)) (concat_windows (concat_windows r1133 r1134) (concat_windows r1136 r1137)))) (concat_windows (concat_windows (concat_windows r1165 (concat_windows r1166 r1167)) (concat_windows (concat_windows r1168 r1170) (concat_windows r1171 r1179))) (concat_windows (concat_windows (concat_windows r1180 r1182) (concat_windows r1183 r1215)) (concat_windows (concat_windows r1247 r1279) (concat_windows r1311 r1343))))) (concat_windows (concat_windows (concat_windows (concat_windows r1375 (concat_windows r1407 r1439)) (concat_windows (concat_windows r1471 r1503) (concat_windows r1535 r1567))) (concat_windows (concat_windows (concat_windows r1599 r1631) (concat_windows r1663 r1695)) (concat_windows (concat_windows r1727 r1759) (concat_windows r1791 r1823)))) (concat_windows (concat_windows (concat_windows r1855 (concat_windows r1887 r1919)) (concat_windows (concat_windows r1943 r1944) (concat_windows r1945 r1946))) (concat_windows (concat_windows (concat_windows r1947 r1962) (concat_windows r1963 r1964)) (concat_windows (concat_windows r1965 r1966) (concat_windows r1998 r2030))))))

#print axioms checked

end ThreeProblems.FCDeficit.Block1
