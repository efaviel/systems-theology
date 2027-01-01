import Stabilization

namespace PaperSeven.DensityTransfer
open Stabilization

/- As in Stabilization, x = 4X, so the doubled losses and allowances in
   the ordinary-path lemma are multiplied by two once more. -/
structure Table where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat

def basic : Table := ⟨26,33,32,27,24⟩
def improved : Table := ⟨26,33,30,27,24⟩

/-- Only the two maxima on odd deletion sizes matter to the proof. -/
def Caps (T : Table) (A B : Nat) : Prop :=
  T.p0 ≤ A ∧ T.p1 ≤ B ∧ T.p2 ≤ A ∧ T.p3 ≤ B ∧ T.p4 ≤ A

def ordinary (a : Nat) : Prop := a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9

def cost (T : Table) (t a : Nat) : Int :=
  if a = 4 then 0 else if a = 6 then 10 else if a = 8 then 36
  else 2*(t : Int) - 2*((if a = 1 then T.p0 else if a = 3 then T.p1
    else if a = 5 then T.p2 else if a = 7 then T.p3 else T.p4 : Nat) : Int)

def Step (T : Table) (x : Sequence) : Prop :=
  ∀ t ≥ 9, ∃ a, stepSize a ∧ x t + cost T t a ≤ x (t-a)

set_option maxHeartbeats 2000000

theorem firstBound {T : Table} (caps : Caps T 32 33) {t a : Nat}
    (ht : 33 ≤ t) (ha : stepSize a) :
    target (t-a) ≤ target t + cost T t a := by
  unfold Caps at caps
  unfold target
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [cost] <;> omega

theorem propagate32 {T : Table} (caps : Caps T 32 33) {x : Sequence} (step : Step T x)
    (base : ∀ t ≤ 32, x t ≤ target t) : ∀ t, x t ≤ target t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t ≤ 32
    · exact base t ht
    obtain ⟨a,ha,hx⟩ := step t (by omega)
    have hp : 0 < a := by unfold stepSize at ha; omega
    have hl := firstBound caps (t := t) (by omega) ha
    have hi := ih (t-a) (by omega)
    omega

theorem firstFailure32 {T : Table} (caps : Caps T 32 33) {x : Sequence} (step : Step T x)
    {t : Nat} (bad : target t < x t) (before : ∀ u < t, x u ≤ target u) : t ≤ 32 := by
  by_contra ht
  have h := propagate32 caps step (fun u hu => before u (by omega)) t
  omega

/-- Allowances for 2X are (0,n-u,5,n-v). -/
def allowance (u v n t : Nat) : Int :=
  if (n-t)%4 = 0 then 0 else if (n-t)%4 = 1 then 2*(n : Int)-2*u
  else if (n-t)%4 = 2 then 10 else 2*(n : Int)-2*v

def starter (u v n t : Nat) : Prop :=
  ((n-t)%4 = 0 ∧ 4 ≤ n-t) ∨ ((n-t)%4 = 2 ∧ 10 ≤ n-t) ∨
  ((n-t)%4 = 1 ∧ u ≤ n-t+1) ∨ ((n-t)%4 = 3 ∧ v ≤ n-t)

structure Plan (A B u v n : Nat) : Prop where
  order : 20 ≤ n
  lowU : 6 ≤ u
  lowV : 7 ≤ v
  uv : u ≤ v+5
  vu : v ≤ u+5
  zeroOne : A ≤ u
  zeroThree : B ≤ v
  twoOne : A+1 ≤ v
  twoThree : B+1 ≤ u
  one : ∀ t ≤ n, (n-t)%4 = 1 → n-t+1 < u →
    9 ≤ t ∧ A+u+5 ≤ n+t ∧ B+u ≤ n+t
  three : ∀ t ≤ n, (n-t)%4 = 3 → n-t < v →
    9 ≤ t ∧ A+v ≤ n+t ∧ B+v+5 ≤ n+t

theorem fromStarter {x : Sequence} (lift : Lifts x)
    {A B u v n t : Nat} (p : Plan A B u v n) (ht : t ≤ n)
    (h : starter u v n t) : x t ≤ x (n-4) + allowance u v n t := by
  have hu := p.lowU
  have hv := p.lowV
  unfold allowance
  rcases h with ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩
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

private theorem remaining {A B u v n t : Nat} (p : Plan A B u v n) (ht : t ≤ n)
    (h : ¬starter u v n t) :
    9 ≤ t ∧ (((n-t)%4 = 0 ∧ t = n) ∨
    ((n-t)%4 = 2 ∧ n ≤ t+6) ∨
    ((n-t)%4 = 1 ∧ A+u+5 ≤ n+t ∧ B+u ≤ n+t) ∨
    ((n-t)%4 = 3 ∧ A+v ≤ n+t ∧ B+v+5 ≤ n+t)) := by
  unfold starter at h
  have hn := p.order
  by_cases h1 : (n-t)%4 = 1
  · have hp := p.one t ht h1 (by omega)
    omega
  by_cases h3 : (n-t)%4 = 3
  · have hp := p.three t ht h3 (by omega)
    omega
  omega

theorem afterDeletion {T : Table} {A B u v n t a : Nat} (caps : Caps T A B)
    (p : Plan A B u v n) (ht : t ≤ n) (h : ¬starter u v n t) (ha : stepSize a) :
    allowance u v n (t-a) ≤ allowance u v n t + cost T t a := by
  obtain ⟨ht9,hr⟩ := remaining p ht h
  have uv := p.uv
  have vu := p.vu
  have h01 := p.zeroOne
  have h03 := p.zeroThree
  have h21 := p.twoOne
  have h23 := p.twoThree
  clear p h
  unfold Caps at caps
  unfold allowance
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [cost] <;> omega

theorem transfer {T : Table} {A B u v n : Nat} (caps : Caps T A B)
    {x : Sequence} (step : Step T x) (lift : Lifts x) (p : Plan A B u v n)
    (t : Nat) (ht : t ≤ n) : x t ≤ x (n-4) + allowance u v n t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : starter u v n t
    · exact fromStarter lift p ht h
    have ht9 := (remaining p ht h).1
    obtain ⟨a,ha,hx⟩ := step t ht9
    have hp : 0 < a := by unfold stepSize at ha; omega
    have hi := ih (t-a) (by omega) (by omega)
    have hb := afterDeletion caps p ht h ha
    omega

theorem repeatAt {T : Table} {A B u v n : Nat} (caps : Caps T A B)
    {x : Sequence} (step : Step T x) (lift : Lifts x) (p : Plan A B u v n) :
    x n = x (n-4) := by
  have hi := transfer caps step lift p n (by omega)
  have hz : allowance u v n n = 0 := by simp [allowance]
  have lo := lift.four (n-4)
  have hn := p.order
  rw [show n-4+4 = n by omega] at lo
  omega

theorem recurrence51 {T : Table} (caps : Caps T 32 33) {x : Sequence}
    (step : Step T x) (lift : Lifts x) {n : Nat} (hn : 51 ≤ n) : x n = x (n-4) := by
  have p : Plan 32 33 34 33 n := by constructor <;> intros <;> omega
  exact repeatAt caps step lift p

theorem threshold51 {T : Table} (caps : Caps T 32 33) {F : Nat → Nat}
    (step : Step T (scaled F)) (lift : Lifts (scaled F))
    {n : Nat} (hn : 51 ≤ n) : F n = F (n-4) + 2*n - 7 := by
  have hi := recurrence51 caps step lift hn
  unfold scaled at hi
  rw [show ((n-4 : Nat) : Int) = (n : Int)-4 by omega] at hi
  have eq : (n : Int)*(n-3) - ((n : Int)-4)*((n : Int)-4-3) = 8*(n : Int)-28 := by ring
  omega

#print axioms firstFailure32
#print axioms transfer
#print axioms recurrence51
#print axioms threshold51

end PaperSeven.DensityTransfer
