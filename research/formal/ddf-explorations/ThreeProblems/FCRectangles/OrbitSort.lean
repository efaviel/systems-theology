import FCRectangles.Moments

namespace ThreeProblems.FCRectangles

open ThreeProblems.FCDual.Residual

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

structure Switch where
  axes : List (Nat × Nat)
  p : Nat
  deriving DecidableEq

def exchange (a : Nat) (ij : Nat × Nat) : Nat :=
  if a.testBit ij.1 == a.testBit ij.2 then a else a ^^^ ((1 <<< ij.1) ||| (1 <<< ij.2))

def swapBits (s : Switch) (a : Nat) : Nat := s.axes.foldl exchange a

def goodSwitch (n : Nat) (A w : List Nat) (s : Switch) : Bool :=
  groupOK n A w s.p && (List.range (2^n)).all fun a => swapBits s a == action n s.p a

def switchPair (s : Switch) (v : Nat × Nat) : Nat × Nat :=
  let a := swapBits s v.1
  let b := swapBits s v.2
  if a < v.1 ∨ (a = v.1 ∧ b < v.2) then (a,b) else v

def orderPair (ss : List Switch) (a b : Nat) := ss.foldl (fun v s => switchPair s v) (a,b)

def namePair (v : Nat × Nat) := Nat.pair v.1 v.2 + 1

def pairKey (ss : List Switch) (a b : Nat) :=
  min (namePair (orderPair ss a b)) (namePair (orderPair ss b a))

noncomputable def value {n : Nat} {A : List Nat} (w : List Nat) (x : Test n A) : Nat → Int
  | 0 => Fintype.card (Same w x)
  | k+1 => moment w x k.unpair.1 k.unpair.2

theorem value_name {n : Nat} {A w : List Nat} (x : Test n A) (p : Nat × Nat) :
    value w x (namePair p) = moment w x p.1 p.2 := by simp [value,namePair]

private theorem order_sound {n : Nat} {A w : List Nat} (x : Test n A) (ss : List Switch)
    (ok : ∀ s ∈ ss, goodSwitch n A w s = true) (p : Nat × Nat)
    (ha : p.1 < 2^n) (hb : p.2 < 2^n) :
    moment w x (orderPair ss p.1 p.2).1 (orderPair ss p.1 p.2).2 = moment w x p.1 p.2 := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih =>
    have good := Bool.and_eq_true_iff.mp (ok s (by simp))
    have e (a) (ha : a<2^n) : swapBits s a = action n s.p a :=
      beq_iff_eq.mp (List.all_eq_true.mp good.2 a (List.mem_range.mpr ha))
    let u := switchPair s p
    have step : u.1 < 2^n ∧ u.2 < 2^n ∧ moment w x u.1 u.2 = moment w x p.1 p.2 := by
      dsimp [u,switchPair]
      split
      · rw [e _ ha,e _ hb]
        exact ⟨pull_bound ..,pull_bound ..,(moment_pull x good.1 ha hb).symm⟩
      · exact ⟨ha,hb,rfl⟩
    exact (ih (fun a h => ok _ (by simp [h])) u step.1 step.2.1).trans step.2.2

theorem value_key {n : Nat} {A w : List Nat} (x : Test n A) {ss : List Switch}
    (ok : ∀ s ∈ ss, goodSwitch n A w s = true) {a b : Nat} (ha : a < 2^n) (hb : b < 2^n) :
    value w x (pairKey ss a b) = moment w x a b := by
  unfold pairKey
  rcases le_total (namePair (orderPair ss a b)) (namePair (orderPair ss b a)) with h | h
  · rw [min_eq_left h,value_name]
    exact order_sound x ss ok (a,b) ha hb
  · rw [min_eq_right h,value_name]
    exact (order_sound x ss ok (b,a) hb ha).trans (moment_comm w x b a)

end ThreeProblems.FCRectangles

