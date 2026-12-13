import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! The integer inequality for recovering all exterior-defect counts
at a deletion fraction of one eighth of the whole order. -/
namespace DeckInverse.Window

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def num (n : ℕ) := (13*n+14).factorial*n.factorial*(n+1).factorial^2
private def den (n : ℕ) := (8*n+8).factorial^2

private theorem step (n : ℕ) : (8*n+9).ascFactorial 8 ^2 <
    (n+1)*(n+2)^2*(13*n+15).ascFactorial 13 := by
  norm_num [Nat.ascFactorial]
  ring_nf
  omega

private theorem num_succ (n : ℕ) : num (n+1) =
    num n * ((n+1)*(n+2)^2*(13*n+15).ascFactorial 13) := by
  unfold num
  rw [show 13*(n+1)+14 = (13*n+14)+13 by omega,← Nat.factorial_mul_ascFactorial]
  simp only [Nat.factorial_succ (n+1),Nat.factorial_succ n]
  ring

private theorem den_succ (n : ℕ) : den (n+1) =
    den n * (8*n+9).ascFactorial 8 ^2 := by
  unfold den
  rw [show 8*(n+1)+8 = (8*n+8)+8 by omega,← Nat.factorial_mul_ascFactorial]
  ring

/-- At the worst case k=7d, the full one-variable histogram inequality
holds for every positive d. Here n=d-1 avoids truncated subtraction. -/
theorem seven_window (n : ℕ) :
    4*(8*n+8).factorial^2 < (13*n+14).factorial*n.factorial*(n+1).factorial^2 := by
  change 4*den n < num n
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have pos : 0<num n := by unfold num; positivity
    calc
      4*den (n+1) = (4*den n)*(8*n+9).ascFactorial 8 ^2 := by rw [den_succ]; ring
      _ ≤ num n*(8*n+9).ascFactorial 8 ^2 := Nat.mul_le_mul_right _ ih.le
      _ < num n*((n+1)*(n+2)^2*(13*n+15).ascFactorial 13) :=
        Nat.mul_lt_mul_of_pos_left (step n) pos
      _ = num (n+1) := (num_succ n).symm

private theorem marked_step (x : ℕ) : (8*(x+13)+9).ascFactorial 8 ^2 <
    (x+14)^3*(13*(x+13)+15).ascFactorial 13 := by
  norm_num [Nat.ascFactorial]
  ring_nf
  omega

/-- Marking one anchor point in the defect count costs a factor d in
the norm, which this strengthened estimate uniformly absorbs. -/
theorem marked_seven_window (n : ℕ) :
    4*(n+1)^2*(8*n+8).factorial^2 <
      (13*n+14).factorial*n.factorial*(n+1).factorial^2 := by
  change 4*(n+1)^2*den n < num n
  by_cases small : n ≤ 13
  · interval_cases n <;> decide +kernel
  obtain ⟨x,rfl⟩ : ∃ x, n=x+13 := ⟨n-13,by omega⟩
  clear small
  induction x with
  | zero => decide +kernel
  | succ x ih =>
    let n := x+13
    let B := (8*n+9).ascFactorial 8 ^2
    let A := (13*n+15).ascFactorial 13
    have improve : B < (n+1)^3*A := marked_step x
    have pos : 0<num n := by unfold num; positivity
    change 4*(n+2)^2*den (n+1) < num (n+1)
    apply Nat.lt_of_mul_lt_mul_left (a:=(n+1)^2)
    calc
      (n+1)^2*(4*(n+2)^2*den (n+1)) = (4*(n+1)^2*den n)*((n+2)^2*B) := by
        rw [den_succ n]; change (n+1)^2*(4*(n+2)^2*(den n*B)) = _; ring
      _ ≤ num n*((n+2)^2*B) := Nat.mul_le_mul_right _ ih.le
      _ < num n*((n+2)^2*((n+1)^3*A)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left improve (by positivity)) pos
      _ = (n+1)^2*num (n+1) := by rw [num_succ n]; change _ = (n+1)^2*(num n*((n+1)*(n+2)^2*A)); ring

end DeckInverse.Window

#print axioms DeckInverse.Window.seven_window
#print axioms DeckInverse.Window.marked_seven_window

