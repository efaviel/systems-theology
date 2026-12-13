import FCRectangles.Certificate

/-! Checking a coordinate switch on its coordinate indices certifies its
action on every subset mask, including masks outside the support. -/

namespace ThreeProblems.FCRectangles

open FCDual.Residual
open FCExact.Catalogue

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

def exchangeIndex (ij : Nat × Nat) (q : Nat) : Nat :=
  if q = ij.1 then ij.2 else if q = ij.2 then ij.1 else q

def indexes (axes : List (Nat × Nat)) (q : Nat) := axes.foldr exchangeIndex q

private theorem exchange_bit (a : Nat) (ij : Nat × Nat) (q : Nat) :
    (exchange a ij).testBit q = a.testBit (exchangeIndex ij q) := by
  rcases ij with ⟨i,j⟩
  by_cases hi : q=i
  · subst q
    by_cases he : i=j
    · subst j
      simp [exchange,exchangeIndex]
    · cases x : a.testBit i <;> cases y : a.testBit j <;>
        simp [exchange,exchangeIndex,x,y,he,Ne.symm he,Nat.shiftLeft_eq,Nat.testBit_two_pow]
  · by_cases hj : q=j
    · subst q
      cases x : a.testBit i <;> cases y : a.testBit j <;>
        simp [exchange,exchangeIndex,x,y,hi,Ne.symm hi,Nat.shiftLeft_eq,Nat.testBit_two_pow]
    · cases x : a.testBit i <;> cases y : a.testBit j <;>
        simp [exchange,exchangeIndex,x,y,hi,hj,Ne.symm hi,Ne.symm hj,Nat.shiftLeft_eq,Nat.testBit_two_pow]

private theorem axes_bit (axes : List (Nat × Nat)) (a q : Nat) :
    (axes.foldl exchange a).testBit q = a.testBit (indexes axes q) := by
  induction axes generalizing a with
  | nil => rfl
  | cons ij axes ih =>
    rw [List.foldl_cons,ih,exchange_bit]
    rfl

private theorem indexes_large {n q : Nat} (axes : List (Nat × Nat))
    (small : ∀ ij ∈ axes, ij.1 < n ∧ ij.2 < n) (hq : n ≤ q) : indexes axes q = q := by
  induction axes with
  | nil => rfl
  | cons ij axes ih =>
    obtain ⟨hx,hy⟩ := small ij (by simp)
    have tail := ih (fun k hk => small k (by simp [hk]))
    change exchangeIndex ij (indexes axes q) = q
    rw [tail]
    simp [exchangeIndex,show q ≠ ij.1 by omega,show q ≠ ij.2 by omega]

def coordinateOK (n : Nat) (A w : List Nat) (s : Switch) : Bool :=
  groupOK n A w s.p && s.axes.all (fun ij => decide (ij.1<n ∧ ij.2<n)) &&
    (List.range n).all (fun i => indexes s.axes i == FCExact.Catalogue.point s.p i)

theorem good_of_coordinate {n : Nat} {A w : List Nat} {s : Switch}
    (h : coordinateOK n A w s = true) : goodSwitch n A w s = true := by
  simp only [coordinateOK,Bool.and_eq_true] at h
  refine Bool.and_eq_true_iff.mpr ⟨h.1.1,List.all_eq_true.mpr ?_⟩
  intro a ha
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro q
  change (s.axes.foldl exchange a).testBit q = (pull s.p a n).testBit q
  rw [axes_bit,pull_testBit]
  by_cases small : q < n
  · have key := beq_iff_eq.mp (List.all_eq_true.mp h.2 q (List.mem_range.mpr small))
    simp [small,key]
  · have big : n ≤ q := Nat.le_of_not_gt small
    have high := indexes_large s.axes (fun k hk => of_decide_eq_true (List.all_eq_true.mp h.1.2 k hk)) big
    have z := Nat.testBit_lt_two_pow ((List.mem_range.mp ha).trans_le (Nat.pow_le_pow_right (by decide) big))
    simp [small,high,z]

def geometrySmall (n : Nat) (A w : List Nat) (ss : List Switch) : Bool :=
  (A.foldr (· ||| ·) 0 == 2^n-1) && ss.eraseDups.all (coordinateOK n A w)

theorem geometry_of_small {n : Nat} {A w : List Nat} {ss : List Switch}
    (h : geometrySmall n A w ss = true) : geometryOK n A w ss = true := by
  obtain ⟨span,ok⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨span,List.all_eq_true.mpr (fun s hs =>
    good_of_coordinate (List.all_eq_true.mp ok s hs))⟩

#print axioms geometry_of_small

end ThreeProblems.FCRectangles
