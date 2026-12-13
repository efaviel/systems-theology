import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra

/-!
# Repeated reports for a binary experiment

A step raises one observation to the next distinct likelihood level and
records the boundary used. A cut makes the step visible. A hidden path
from a negative score to a positive score is a strict decision conflict.
The path criterion below works on any increasing score graph.
-/

namespace RepeatedReports

variable {X I : Type*}

open Finset

/-- Pooling likelihood differences in one cell preserves Bayes success
exactly when no two of its words demand opposite strict decisions. -/
theorem no_loss_iff (S : Finset X) (d : X → ℝ) :
    |∑ x ∈ S, d x| = ∑ x ∈ S, |d x| ↔
    ∀ x ∈ S, ∀ y ∈ S, d x < 0 → d y ≤ 0 := by
  classical
  constructor
  · intro eq x hx y hy neg
    by_contra! pos
    have lt : (∑ i ∈ S, d i) < ∑ i ∈ S, |d i| :=
      sum_lt_sum (fun i _ => le_abs_self _) ⟨x,hx,by rw [abs_of_neg neg]; linarith⟩
    have gt : -(∑ i ∈ S, d i) < ∑ i ∈ S, |d i| := by
      rw [← sum_neg_distrib]
      exact sum_lt_sum (fun i _ => neg_le_abs _) ⟨y,hy,by rw [abs_of_pos pos]; linarith⟩
    rcases le_total 0 (∑ i ∈ S, d i) with h | h
    · rw [abs_of_nonneg h] at eq
      exact lt.ne eq
    · rw [abs_of_nonpos h] at eq
      exact gt.ne eq
  · intro ok
    by_cases existsNeg : ∃ i ∈ S, d i < 0
    · obtain ⟨i,hi,neg⟩ := existsNeg
      have all := fun j hj => ok i hi j hj neg
      rw [abs_of_nonpos (sum_nonpos all), ← sum_neg_distrib]
      exact sum_congr rfl fun j hj => (abs_of_nonpos (all j hj)).symm
    · have all : ∀ i ∈ S, 0 ≤ d i := fun i hi =>
        le_of_not_gt (fun bad => existsNeg ⟨i,hi,bad⟩)
      rw [abs_of_nonneg (sum_nonneg all)]
      exact sum_congr rfl fun j hj => (abs_of_nonneg (all j hj)).symm

/-- An invisible path in the graph after the selected boundaries are cut. -/
inductive Hidden (step : X → I → X → Prop) (cut : I → Prop) (a : X) : X → Prop
  | nil : Hidden step cut a a
  | next {b c : X} {i : I} : Hidden step cut a b → step b i c → ¬ cut i → Hidden step cut a c

def Safe (score : X → ℝ) (step : X → I → X → Prop) (cut : I → Prop) : Prop :=
  ∀ a b, Hidden step cut a b → score a < 0 → score b ≤ 0

/-- Strict crossings force a cut. A tie gives a two-cut clause, including loops. -/
def Covers (score : X → ℝ) (step : X → I → X → Prop) (cut : I → Prop) : Prop :=
  (∀ a i b, step a i b → score a < 0 → 0 < score b → cut i) ∧
  (∀ a i b j c, step a i b → step b j c → score b = 0 → cut i ∨ cut j)

theorem safe_iff_covers (score : X → ℝ) (step : X → I → X → Prop) (cut : I → Prop)
    (up : ∀ a i b, step a i b → score a < score b) :
    Safe score step cut ↔ Covers score step cut := by
  classical
  constructor
  · intro ok
    constructor
    · intro a i b e ha hb
      by_contra miss
      exact hb.not_ge (ok a b (.next .nil e miss) ha)
    · intro a i b j c ab bc zero
      by_contra! miss
      have ha := (up _ _ _ ab).trans_eq zero
      have hc := zero.symm.trans_lt (up _ _ _ bc)
      exact hc.not_ge (ok a c (.next (.next .nil ab miss.1) bc miss.2) ha)
  · rintro ⟨single,pair⟩ a b walk neg
    have good : score b ≤ 0 ∧ (score b = 0 → ∃ p i, step p i b ∧ ¬ cut i) := by
      induction walk with
      | nil => exact ⟨neg.le,fun eq => (neg.ne eq).elim⟩
      | @next u v j _ edge hidden ih =>
        refine ⟨?_,fun _ => ⟨u,j,edge,hidden⟩⟩
        by_contra! pos
        rcases ih.1.eq_or_lt with zero | low
        · obtain ⟨p,i,e,miss⟩ := ih.2 zero
          exact hidden ((pair p i u j v e edge zero).resolve_left miss)
        · exact hidden (single u j v edge low pos)
    exact good.1

/-- If two moves at a tie concern distinct coordinates they commute.
The other corner of their square forces one boundary unless the gaps agree. -/
theorem equal_gap {score : X → ℝ} {step : X → I → X → Prop}
    {a b c d : X} {i j : I}
    (lo : score a < 0) (hi : 0 < score c) (zero : score b = 0)
    (alt₁ : step a j d) (alt₂ : step d i c)
    (freeI : ∀ u v, step u i v → score u < 0 → score v ≤ 0)
    (freeJ : ∀ u v, step u j v → score u < 0 → score v ≤ 0)
    (square : score b + score d = score a + score c) :
    score b - score a = score c - score b := by
  have h := freeJ a d alt₁ lo
  have k : 0 ≤ score d := by
    by_contra! neg
    exact hi.not_ge (freeI d c alt₂ neg)
  linarith

/-- Negative letters score -q, positive letters q or q+1. In a binary
report cell with k positive letters exactly h can take the larger score. -/
def wins (q n k h : ℕ) : Prop := q * n < 2*q*k + h

def loses (q n k h : ℕ) : Prop := 2*q*k + h < q * n

def mergeSafe (q n : ℕ) : Prop :=
  ∀ k ≤ n, ∀ a ≤ k, ∀ b ≤ k, loses q n k a → ¬ wins q n k b

theorem merge_iff (q n : ℕ) :
    mergeSafe q n ↔ ∀ k ≤ n, 2*q*k < q*n → 2*q*k+k ≤ q*n := by
  constructor
  · intro ok k h low
    have := ok k h 0 (Nat.zero_le _) k le_rfl (by simpa [loses] using low)
    simpa [wins] using this
  · intro ok k h a _ b hb low high
    unfold loses at low
    unfold wins at high
    have := ok k h (by omega)
    omega

/-- The largest count strictly below the midpoint gives the tightest cell. -/
theorem midpoint (q m r : ℕ) (hq : 0 < q) (hr : r = 1 ∨ r = 2) :
    mergeSafe q (2*m+r) ↔ m ≤ q*r := by
  rw [merge_iff]
  have eq : q*(2*m+r) = 2*q*m + q*r := by ring
  have pos : 0 < q*r := Nat.mul_pos hq (by omega)
  constructor
  · intro ok
    have := ok m (by omega) (by omega)
    omega
  · intro limit k _ low
    have bound : k ≤ m := by
      by_contra! h
      have big := Nat.mul_le_mul_left q (show 2*m+r ≤ 2*k by omega)
      rw [show q*(2*k) = 2*q*k by ring] at big
      omega
    have := Nat.mul_le_mul_left (2*q) bound
    omega

theorem odd (q m : ℕ) (hq : 0 < q) : mergeSafe q (2*m+1) ↔ m ≤ q := by
  simpa using midpoint q m 1 hq (Or.inl rfl)

theorem even (q m : ℕ) (hq : 0 < q) : mergeSafe q (2*m+2) ↔ m ≤ 2*q := by
  simpa [Nat.mul_comm q 2] using midpoint q m 2 hq (Or.inr rfl)

/-- q consecutive failures followed immediately by recoveries, at alternating horizons. -/
theorem oscillation (q m : ℕ) (hq : 0 < q) (lo : q < m) (hi : m ≤ 2*q) :
    ¬mergeSafe q (2*m+1) ∧ mergeSafe q (2*m+2) :=
  ⟨fun h => lo.not_ge ((odd q m hq).mp h),(even q m hq).mpr hi⟩

/-- A surviving two-draw cut cannot contain a reflected score in its interior.
The third argument is the score of the other observation. -/
theorem reflected_exclusion {a b t : ℝ} (safe : ¬ (a + t < 0 ∧ 0 < b + t)) :
    ¬ (a < -t ∧ -t < b) := by
  rintro ⟨h, k⟩
  exact safe ⟨by linarith, by linarith⟩

/-- A cut across zero forces either a strict crossing or a loop at a tie. -/
theorem zero_cut {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (a + a < 0 ∧ 0 < b + a) ∨ (a + b < 0 ∧ 0 < b + b) ∨ a + b = 0 := by
  rcases lt_trichotomy (a + b) 0 with h | h | h
  · exact Or.inr (Or.inl ⟨h, by linarith⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inl ⟨by linarith, by linarith⟩

/-- The symmetric grid has odd size. Consecutive and mirror-image cuts
have opposite colors when a cut is colored by the parity of its index. -/
theorem cut_parity (i j m : ℕ)
    (edge : i+1 = j ∨ j+1 = i ∨ i+j = 2*m+1) : i%2 ≠ j%2 := by omega

/-- Pair sums in the quadratic code are unique up to exchange. The two
bounds keep the sum of squared indices below the radix. -/
theorem radix_pair (B a b c d : ℤ)
    (lo : a*a+b*b < B) (hi : c*c+d*d < B)
    (eq : (B*a+a*a)+(B*b+b*b) = (B*c+c*c)+(B*d+d*d)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hB : 0 < B := by nlinarith [sq_nonneg a, sq_nonneg b]
  have s : a + b = c + d := by
    rcases lt_trichotomy (a+b) (c+d) with h | h | h
    · have step := mul_le_mul_of_nonneg_left (show a+b+1 ≤ c+d by omega) hB.le
      nlinarith [sq_nonneg c, sq_nonneg d]
    · exact h
    · have step := mul_le_mul_of_nonneg_left (show c+d+1 ≤ a+b by omega) hB.le
      nlinarith [sq_nonneg a, sq_nonneg b]
  have e : a*a+b*b = c*c+d*d := by
    nlinarith [congrArg (fun x : ℤ => B*x) s]
  have f : (a-c)*(a-d) = 0 := by
    nlinarith [congrArg (fun x : ℤ => x*x) s, congrArg (fun x : ℤ => a*x) s]
  rcases mul_eq_zero.mp f with h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- In a tied triple with two positive block scores, the negative score
must be an edge threshold with precisely these endpoints. Offset three
would be a guard. Offsets zero and one pick the two levels of a block. -/
theorem triple_tie (B H a b c d u v w : ℤ)
    (lo : a*a+b*b < B) (hi : c*c+d*d < B)
    (hu : u=0 ∨ u=1) (hv : v=0 ∨ v=1) (hw : w=1 ∨ w=3)
    (tie : (H+6*(B*a+a*a)+u)+(H+6*(B*b+b*b)+v) =
           (H+6*(B*c+c*c))+(H+6*(B*d+d*d))+w) :
    w=1 ∧ u+v=1 ∧ ((a=c ∧ b=d) ∨ (a=d ∧ b=c)) := by
  have aux : 6*((B*a+a*a)+(B*b+b*b)) + u + v =
      6*((B*c+c*c)+(B*d+d*d))+w := by linarith
  exact ⟨by omega, by omega, radix_pair B a b c d lo hi (by omega)⟩

end RepeatedReports
