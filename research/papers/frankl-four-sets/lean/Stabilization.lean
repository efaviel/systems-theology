import Mathlib.Tactic.Ring

namespace PaperSeven.Stabilization

/-- x is four times the paper's X. The comparison values below are four times e. -/
abbrev Sequence := Nat → Int

def target (t : Nat) : Int :=
  if t%4 = 0 then 4 else if t%4 = 3 then 8 else 6

def stepSize (a : Nat) : Prop :=
  a = 4 ∨ a = 6 ∨ a = 8 ∨ a = 1 ∨ a = 5 ∨ a = 9 ∨ a = 3 ∨ a = 7

def loss (t a : Nat) : Int :=
  if a = 4 then 0 else if a = 6 then 10 else if a = 8 then 36
  else if a = 1 ∨ a = 5 ∨ a = 9 then 2*(t : Int)-84 else 2*(t : Int)-86

def deletion (x : Sequence) : Prop :=
  ∀ t : Nat, 9 ≤ t → ∃ a, stepSize a ∧ x t + loss t a ≤ x (t-a)

structure Lifts (x : Sequence) : Prop where
  four : ∀ t, x t ≤ x (t+4)
  six : ∀ t, x t ≤ x (t+6) + 10
  one : ∀ t, x t ≤ x (t+1) + 2*(t : Int)-2
  three : ∀ t, x t ≤ x (t+3) + 2*(t : Int)

set_option maxHeartbeats 2000000

theorem loss_preserves_target {t a : Nat} (ht : 43 ≤ t) (ha : stepSize a) :
    target (t-a) ≤ target t + loss t a := by
  unfold target loss
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem propagate {x : Sequence} (step : deletion x)
    (base : ∀ t ≤ 42, x t ≤ target t) : ∀ t, x t ≤ target t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t ≤ 42
    · exact base t ht
    obtain ⟨a,ha,hx⟩ := step t (by omega)
    have hp : 0 < a := by unfold stepSize at ha; omega
    have hl := loss_preserves_target (t := t) (by omega) ha
    have hi := ih (t-a) (by omega)
    omega

theorem first_failure {x : Sequence} (step : deletion x) {t : Nat}
    (bad : target t < x t) (before : ∀ u < t, x u ≤ target u) : t ≤ 42 := by
  by_contra ht
  have h := propagate step (fun u hu => before u (by omega)) t
  omega

/-- For t ≤ n, (n-t) mod 4 represents the signed residue (n-4)-t. -/
def budget (n t : Nat) : Int :=
  if (n-t)%4 = 0 then 0 else if (n-t)%4 = 1 then 2*(n : Int)-88
  else if (n-t)%4 = 2 then 10 else 2*(n : Int)-86

def direct (n t : Nat) : Prop :=
  ((n-t)%4 = 0 ∧ 4 ≤ n-t) ∨ ((n-t)%4 = 2 ∧ 10 ≤ n-t) ∨
  (((n-t)%4 = 1 ∨ (n-t)%4 = 3) ∧ 43 ≤ n-t)

theorem forward {x : Sequence} (lift : Lifts x) {t m : Nat}
    (ht : t ≤ m) (hr : (m-t)%4 = 0) : x t ≤ x m := by
  have go : ∀ k : Nat, x t ≤ x (t+4*k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : t+4*(k+1) = t+4*k+4 := by omega
      rw [e]
      exact Int.le_trans ih (lift.four _)
  have h := go ((m-t)/4)
  have e : t + 4*((m-t)/4) = m := by omega
  rwa [e] at h

theorem direct_bound {x : Sequence} (lift : Lifts x) {n t : Nat} (ht : t ≤ n)
    (h : direct n t) : x t ≤ x (n-4) + budget n t := by
  unfold budget
  rcases h with ⟨h,g⟩ | ⟨h,g⟩ | ⟨h|h,g⟩
  · have hf := forward lift (t := t) (m := n-4) (by omega) (by omega)
    omega
  · have hf := forward lift (t := t+6) (m := n-4) (by omega) (by omega)
    have := lift.six t
    omega
  · have hf := forward lift (t := t+1) (m := n-4) (by omega) (by omega)
    have := lift.one t
    omega
  · have hf := forward lift (t := t+3) (m := n-4) (by omega) (by omega)
    have := lift.three t
    omega

theorem step_budget {n t a : Nat} (hn : 66 ≤ n) (ht : t ≤ n)
    (h : ¬direct n t) (ha : stepSize a) :
    budget n (t-a) ≤ budget n t + loss t a := by
  unfold direct at h
  unfold budget loss
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem bound {x : Sequence} (step : deletion x) (lift : Lifts x)
    {n : Nat} (hn : 66 ≤ n) (t : Nat) (ht : t ≤ n) :
    x t ≤ x (n-4) + budget n t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : direct n t
    · exact direct_bound lift ht h
    have h9 : 9 ≤ t := by unfold direct at h; omega
    obtain ⟨a,ha,hx⟩ := step t h9
    have hp : 0 < a := by unfold stepSize at ha; omega
    have hi := ih (t-a) (by omega) (by omega)
    have hb := step_budget hn ht h ha
    omega

theorem recurrence {x : Sequence} (step : deletion x) (lift : Lifts x)
    {n : Nat} (hn : 66 ≤ n) : x n = x (n-4) := by
  have hi := bound step lift hn n (by omega)
  have hz : budget n n = 0 := by simp [budget]
  have lo := lift.four (n-4)
  rw [show n-4+4 = n by omega] at lo
  omega

def scaled (F : Nat → Nat) (n : Nat) : Int :=
  4*((F n : Int)-1) - (n : Int)*((n : Int)-3)

theorem threshold {F : Nat → Nat} (step : deletion (scaled F)) (lift : Lifts (scaled F))
    {n : Nat} (hn : 66 ≤ n) : F n = F (n-4) + 2*n - 7 := by
  have hi := recurrence step lift hn
  unfold scaled at hi
  rw [show ((n-4 : Nat) : Int) = (n : Int)-4 by omega] at hi
  have eq : (n : Int)*(n-3) - ((n : Int)-4)*((n : Int)-4-3) = 8*(n : Int)-28 := by ring
  omega

def anchor (n : Nat) : Nat :=
  if n%4 = 0 then 64 else if n%4 = 1 then 65 else if n%4 = 2 then 62 else 63

theorem constants {x : Sequence} (step : deletion x) (lift : Lifts x) (n : Nat) (hn : 62 ≤ n) :
    x n = x (anchor n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : 66 ≤ n
    · have e : anchor (n-4) = anchor n := by
        unfold anchor
        rw [show (n-4)%4 = n%4 by omega]
      rw [recurrence step lift h, ih (n-4) (by omega) (by omega),e]
    · have options : n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 := by omega
      rcases options with rfl|rfl|rfl|rfl <;> rfl

def errorTerm (F : Nat → Nat) (n : Nat) : Int :=
  4*(F n : Int) - (n : Int)*((n : Int)-3)

theorem permanent {F : Nat → Nat} (step : deletion (scaled F)) (lift : Lifts (scaled F))
    (n : Nat) (hn : 62 ≤ n) : errorTerm F n = errorTerm F (anchor n) := by
  have he := constants step lift n hn
  unfold scaled at he
  unfold errorTerm
  omega

#print axioms propagate
#print axioms first_failure
#print axioms bound
#print axioms recurrence
#print axioms threshold
#print axioms constants
#print axioms permanent

end PaperSeven.Stabilization
