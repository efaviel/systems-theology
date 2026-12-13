import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Finite integer linear combinations detect a nonzero coefficient of a small signed table. -/

namespace ThreeProblems.DeckDegrees

open Finset

abbrev Row (n : ℕ) := Fin n → ℤ

def pairing {n : ℕ} (c q : Row n) : ℤ := ∑ j : Fin n, c j * q j

def mass {n : ℕ} (c : Row n) : ℤ := ∑ j : Fin n, |c j|

def combination {n : ℕ} (B : ℕ → Row n) : List (ℕ × ℤ) → Row n
  | [] => fun _ => 0
  | (s,k) :: rest => fun j => k * B s j + combination B rest j

theorem pairing_combination {n : ℕ} (c : Row n) (B : ℕ → Row n)
    (hB : ∀ s, pairing c (B s) = 0) (terms : List (ℕ × ℤ)) :
    pairing c (combination B terms) = 0 := by
  induction terms with
  | nil => simp [pairing, combination]
  | cons t ts ih =>
    obtain ⟨s,k⟩ := t
    change (∑ j : Fin n, c j * (k * B s j + combination B ts j)) = 0
    simp_rw [mul_add, mul_left_comm (c _) k]
    rw [sum_add_distrib, ← mul_sum]
    change k * pairing c (B s) + pairing c (combination B ts) = 0
    rw [hB, ih]
    simp

theorem coordinate_bound {n : ℕ} (c : Row n) (j : Fin n) : |c j| ≤ mass c :=
  single_le_sum (f := fun x => |c x|) (fun x _ => abs_nonneg (c x)) (mem_univ j)

def Known {n : ℕ} (c : Row n) (done : List ℕ) : Prop :=
  ∀ j : Fin n, j.val ∈ done → c j = 0

theorem separated {n : ℕ} (c q : Row n) (w : Fin n) (done : List ℕ) (p : ℤ)
    (hc : mass c ≤ 30) (hz : pairing c q = 0) (held : Known c done)
    (hp : 0 ≤ p) (hw : 29*p < |q w|)
    (small : ∀ j : Fin n, j.val ∉ done → j ≠ w → |q j| ≤ p) : c w = 0 := by
  by_contra hn
  have hpos : 0 < |c w| := abs_pos.mpr hn
  let rest := (univ : Finset (Fin n)).erase w
  have hr : (∑ j ∈ rest, |c j|) ≤ 29 := by
    have e := sum_erase_add (univ : Finset (Fin n)) (fun j => |c j|) (mem_univ w)
    change (∑ j ∈ rest, |c j|) + |c w| = mass c at e
    omega
  have he : (∑ j ∈ rest, c j*q j) = -(c w*q w) := by
    have e := sum_erase_add (univ : Finset (Fin n)) (fun j => c j*q j) (mem_univ w)
    change (∑ j ∈ rest, c j*q j) + c w*q w = pairing c q at e
    rw [hz] at e
    omega
  have hu : |c w*q w| ≤ 29*p := calc
    _ = |∑ j ∈ rest, c j*q j| := by rw [he, abs_neg]
    _ ≤ ∑ j ∈ rest, |c j*q j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ rest, |c j| * p := by
      apply sum_le_sum
      intro j hj
      by_cases h : j.val ∈ done
      · simp [held j h]
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (small j h (ne_of_mem_erase hj)) (abs_nonneg _)
    _ = (∑ j ∈ rest, |c j|) * p := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hr hp
  rw [abs_mul] at hu
  have hw1 : (1:ℤ) ≤ |c w| := by omega
  have hl := mul_le_mul_of_nonneg_right hw1 (abs_nonneg (q w))
  linarith

theorem modular {n : ℕ} (c q : Row n) (w : Fin n) (done : List ℕ)
    (hc : mass c ≤ 30) (hz : pairing c q = 0) (held : Known c done)
    (hw : q w ≡ 1 [ZMOD 31])
    (small : ∀ j : Fin n, j.val ∉ done → j ≠ w → q j ≡ 0 [ZMOD 31]) : c w = 0 := by
  have eq : pairing c q ≡ c w * q w [ZMOD 31] := by
    apply Int.sum_modEq_single (by simp)
    intro j _ hn
    by_cases h : j.val ∈ done
    · simp [held j h]
    · simpa using (small j h hn).mul_left (c j)
  have out : (0 : ℤ) ≡ c w [ZMOD 31] := by
    simpa [hz] using eq.trans (hw.mul_left (c w))
  have v := (coordinate_bound c w).trans hc
  have h := abs_le.mp v
  change 0 % 31 = c w % 31 at out
  omega

structure Step where
  target : ℕ
  peak : ℤ
  terms : List (ℕ × ℤ)
  deriving Repr

def stepCheck {n : ℕ} (B : ℕ → Row n) (done : List ℕ) (s : Step) : Bool :=
  decide (∀ w : Fin n, w.val = s.target →
    if s.peak < 0 then
      (combination B s.terms w) % 31 = 1 ∧
        ∀ j : Fin n, j.val ∉ done → j ≠ w → (combination B s.terms j) % 31 = 0
    else
      29*s.peak < |combination B s.terms w| ∧
        ∀ j : Fin n, j.val ∉ done → j ≠ w → |combination B s.terms j| ≤ s.peak)

theorem step_sound {n : ℕ} (c : Row n) (B : ℕ → Row n) (s : Step) (done : List ℕ)
    (hc : mass c ≤ 30) (hB : ∀ i, pairing c (B i) = 0) (held : Known c done)
    (test : stepCheck B done s = true) : Known c (s.target :: done) := by
  intro j hj
  rcases List.mem_cons.mp hj with hj | hj
  · have e := of_decide_eq_true test j hj
    have z := pairing_combination c B hB s.terms
    by_cases h : s.peak < 0
    · simp only [h, ite_true] at e
      exact modular c _ j done hc z held e.1 e.2
    · simp only [h, ite_false] at e
      exact separated c _ j done s.peak hc z held (by omega) e.1 e.2
  · exact held j hj

def replay {n : ℕ} (B : ℕ → Row n) (done : List ℕ) : List Step → Bool
  | [] => decide (∀ j : Fin n, j.val ∈ done)
  | s::rest => stepCheck B done s && replay B (s.target::done) rest

theorem replay_sound {n : ℕ} (c : Row n) (B : ℕ → Row n) (hc : mass c ≤ 30)
    (hB : ∀ i, pairing c (B i) = 0) (done : List ℕ) (ss : List Step)
    (held : Known c done) (tested : replay B done ss = true) : ∀ j, c j = 0 := by
  induction ss generalizing done with
  | nil => exact fun j => held j (of_decide_eq_true tested j)
  | cons s ss ih =>
    obtain ⟨hs,hh⟩ := Bool.and_eq_true_iff.mp tested
    exact ih _ (step_sound c B s done hc hB held hs) hh

end ThreeProblems.DeckDegrees
