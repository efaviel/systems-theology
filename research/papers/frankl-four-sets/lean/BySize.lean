import FourValues

/-! Arithmetic transfer for two ordinary costs indexed by the parity of
the path length. The estimates are expressed in units of E = 4X+4. -/
namespace Paper7.Transfer

def PathDeletes (E : ℕ → ℤ) (c1 c3 : ℤ) : Prop :=
  ∀ n ≥ 9, E n ≤ E (n-4) ∨ E n ≤ E (n-6) - 10 ∨
    (∃ t < n, (t+1)%4=n%4 ∧ E n ≤ E t - 2*((n:ℤ)-c1)) ∨
    (∃ t < n, (t+3)%4=n%4 ∧ E n ≤ E t - 2*((n:ℤ)-c3))

structure GapData (c1 c3 d1 d3 : ℤ) : Prop where
  lower : 9 ≤ d1 ∧ 9 ≤ d3
  upper : d1 ≤ 28 ∧ d3 ≤ 28
  cross : d1 ≤ d3+5 ∧ d3 ≤ d1+5
  one : c1+5 ≤ 2*d1+2 ∧ c3 ≤ 2*d1+2
  three : c3+5 ≤ 2*d3+1 ∧ c1 ≤ 2*d3+1

def gap (d1 d3 : ℤ) (m t : ℕ) : ℤ :=
  if t%4=m%4 then 0 else if (t+1)%4=m%4 then 2*d1
  else if (t+2)%4=m%4 then 10 else 2*d3

variable {d1 d3 c1 c3 : ℤ} {m t : ℕ} {E : ℕ → ℤ}

theorem g0 (h : t%4=m%4) : gap d1 d3 m t = 0 := by
  unfold gap
  rw [ite_eq_left h]

theorem g1 (h : (t+1)%4=m%4) : gap d1 d3 m t = 2*d1 := by
  unfold gap
  rw [ite_eq_right (by omega),ite_eq_left h]

theorem g2 (h : (t+2)%4=m%4) : gap d1 d3 m t = 10 := by
  unfold gap
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left h]

theorem g3 (h : (t+3)%4=m%4) : gap d1 d3 m t = 2*d3 := by
  unfold gap
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem gapOne
    (data : GapData c1 c3 d1 d3)
    (lift4 : ∀ n, E n ≤ E (n+4))
    (unused : ∀ n, E n + 2 - 2*(n:ℤ) ≤ E (n+1))
    (del : PathDeletes E c1 c3)
    (hm : 32 ≤ m) (one : (t+1)%4=m%4)
    (ih : ∀ a < t, E a ≤ E m + gap d1 d3 m a) :
    E t ≤ E m + 2*d1 := by
  have lo := data.lower.1
  have hi := data.upper.1
  by_cases early : (t:ℤ) ≤ d1+1
  · have up := (unused t).trans (stride E lift4 (by omega) one)
    omega
  have cross := data.cross.2
  have cost := data.one
  rcases del t (by omega) with h4|h6|⟨a,ha,h,c⟩|⟨a,ha,h,c⟩
  · have up := ih (t-4) (by omega)
    rw [g1 (by omega)] at up
    omega
  · have up := ih (t-6) (by omega)
    rw [g3 (by omega)] at up
    omega
  · have up := ih a ha
    rw [g2 (by omega)] at up
    omega
  · have up := ih a ha
    rw [g0 (by omega)] at up
    omega

theorem gapThree
    (data : GapData c1 c3 d1 d3)
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift3 : ∀ n, E n - 2*(n:ℤ) ≤ E (n+3))
    (del : PathDeletes E c1 c3)
    (hm : 32 ≤ m) (three : (t+3)%4=m%4)
    (ih : ∀ a < t, E a ≤ E m + gap d1 d3 m a) :
    E t ≤ E m + 2*d3 := by
  have lo := data.lower.2
  have hi := data.upper.2
  by_cases early : (t:ℤ) ≤ d3
  · have up := (lift3 t).trans (stride E lift4 (by omega) three)
    omega
  have cross := data.cross.1
  have cost := data.three
  rcases del t (by omega) with h4|h6|⟨a,ha,h,c⟩|⟨a,ha,h,c⟩
  · have up := ih (t-4) (by omega)
    rw [g3 (by omega)] at up
    omega
  · have up := ih (t-6) (by omega)
    rw [g1 (by omega)] at up
    omega
  · have up := ih a ha
    rw [g0 (by omega)] at up
    omega
  · have up := ih a ha
    rw [g2 (by omega)] at up
    omega

theorem gapTwo
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift6 : ∀ n, E n - 10 ≤ E (n+6))
    (del : PathDeletes E c1 c3) (hc : compat E)
    (hm : 32 ≤ m) (two : (t+2)%4=m%4)
    (limit : max (c1+d3) (c3+d1) ≤ (m:ℤ)+4)
    (ih : ∀ a < t, E a ≤ E m + gap d1 d3 m a) :
    E t ≤ E m + 10 := by
  by_cases early : t+6 ≤ m
  · have up := (lift6 t).trans (stride E lift4 early (by omega))
    omega
  obtain ⟨z,hz⟩ := hc.2 t m (by omega)
  rcases del t (by omega) with h4|h6|⟨a,ha,h,c⟩|⟨a,ha,h,c⟩
  · have up := ih (t-4) (by omega)
    rw [g2 (by omega)] at up
    omega
  · have up := ih (t-6) (by omega)
    rw [g0 (by omega)] at up
    omega
  · have up := ih a ha
    rw [g3 (by omega)] at up
    omega
  · have up := ih a ha
    rw [g1 (by omega)] at up
    omega

theorem compareBySize
    (data : GapData c1 c3 d1 d3)
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift6 : ∀ n, E n - 10 ≤ E (n+6))
    (lift3 : ∀ n, E n - 2*(n:ℤ) ≤ E (n+3))
    (unused : ∀ n, E n + 2 - 2*(n:ℤ) ≤ E (n+1))
    (del : PathDeletes E c1 c3) (hc : compat E)
    (hm : 32 ≤ m) (limit : max (c1+d3) (c3+d1) ≤ (m:ℤ)+4)
    (t : ℕ) (ht : t ≤ m+3) :
    E t ≤ E m + gap d1 d3 m t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have recStep : ∀ a < t, E a ≤ E m + gap d1 d3 m a :=
      fun a ha => ih a ha (by omega)
    have split : t%4=m%4 ∨ (t+1)%4=m%4 ∨ (t+2)%4=m%4 ∨ (t+3)%4=m%4 := by omega
    rcases split with h|h|h|h
    · rw [g0 h, add_zero]
      exact stride E lift4 (by omega) h
    · rw [g1 h]
      exact gapOne data lift4 unused del hm h recStep
    · rw [g2 h]
      exact gapTwo lift4 lift6 del hc hm h limit recStep
    · rw [g3 h]
      exact gapThree data lift4 lift3 del hm h recStep

theorem permanentBySize
    (data : GapData c1 c3 d1 d3)
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift6 : ∀ n, E n - 10 ≤ E (n+6))
    (lift3 : ∀ n, E n - 2*(n:ℤ) ≤ E (n+3))
    (unused : ∀ n, E n + 2 - 2*(n:ℤ) ≤ E (n+1))
    (del : PathDeletes E c1 c3) (hc : compat E)
    {n : ℕ} (hn : 36 ≤ n)
    (lim1 : max (c1+d3) (c3+d1) ≤ (n:ℤ))
    (lim2 : max (c1+d1) (c3+d3) ≤ (n:ℤ)+1) :
    E n = E (n-4) := by
  have lo := lift4 (n-4)
  rw [show n-4+4=n by omega] at lo
  have ih := compareBySize data lift4 lift6 lift3 unused del hc
    (show 32 ≤ n-4 by omega) (by omega)
  obtain ⟨z,hz⟩ := hc.1 n (n-4) (by omega)
  rcases del n (by omega) with h4|h6|⟨a,ha,h,c⟩|⟨a,ha,h,c⟩
  · omega
  · have up := ih (n-6) (by omega)
    rw [g2 (by omega)] at up
    omega
  · have up := ih a (by omega)
    rw [g1 (by omega)] at up
    omega
  · have up := ih a (by omega)
    rw [g3 (by omega)] at up
    omega

theorem data51 : GapData 32 33 18 19 := by constructor <;> omega

theorem data48 : GapData 30 31 17 18 := by constructor <;> omega

theorem data51strong : GapData 30 33 17 19 := by constructor <;> omega

theorem bound51
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift6 : ∀ n, E n - 10 ≤ E (n+6))
    (lift3 : ∀ n, E n - 2*(n:ℤ) ≤ E (n+3))
    (unused : ∀ n, E n + 2 - 2*(n:ℤ) ≤ E (n+1))
    (del : PathDeletes E 32 33) (hc : compat E)
    {n : ℕ} (hn : 51 ≤ n) :
    E n = E (n-4) := by
  exact permanentBySize data51 lift4 lift6 lift3 unused del hc (by omega)
    (by omega) (by omega)

theorem bound48
    (lift4 : ∀ n, E n ≤ E (n+4))
    (lift6 : ∀ n, E n - 10 ≤ E (n+6))
    (lift3 : ∀ n, E n - 2*(n:ℤ) ≤ E (n+3))
    (unused : ∀ n, E n + 2 - 2*(n:ℤ) ≤ E (n+1))
    (del : PathDeletes E 30 31) (hc : compat E)
    {n : ℕ} (hn : 48 ≤ n) :
    E n = E (n-4) := by
  exact permanentBySize data48 lift4 lift6 lift3 unused del hc (by omega)
    (by omega) (by omega)

def targetE (n : ℕ) : ℤ :=
  if n%4=0 then 8 else if n%4=3 then 12 else 10

theorem propagation {N : ℕ} (hN : 9 ≤ N) (del : PathDeletes E c1 c3)
    (base : ∀ n ≤ N, E n ≤ targetE n)
    (check1 : ∀ m t : ℕ, N < m → (t+1)%4=m%4 →
        targetE t - 2*((m:ℤ)-c1) ≤ targetE m)
    (check3 : ∀ m t : ℕ, N < m → (t+3)%4=m%4 →
        targetE t - 2*((m:ℤ)-c3) ≤ targetE m)
    (n : ℕ) : E n ≤ targetE n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases early : n ≤ N
    · exact base n early
    rcases del n (by omega) with h4|h6|⟨a,ha,h,c⟩|⟨a,ha,h,c⟩
    · have up := ih (n-4) (by omega)
      have same : targetE (n-4) = targetE n := by
        unfold targetE
        rw [show (n-4)%4=n%4 by omega]
      omega
    · have up := ih (n-6) (by omega)
      have over : targetE (n-6) - 10 ≤ targetE n := by
        unfold targetE
        split_ifs <;> omega
      omega
    · have up := ih a ha
      have cost := check1 n a (by omega) h
      omega
    · have up := ih a ha
      have cost := check3 n a (by omega) h
      omega

theorem propagation32 (del : PathDeletes E 32 33)
    (base : ∀ n ≤ 32, E n ≤ targetE n) (n : ℕ) : E n ≤ targetE n := by
  refine propagation (by decide : 9 ≤ 32) del base ?_ ?_ n <;>
    intro m t high congr <;> unfold targetE <;> split_ifs <;> omega

theorem propagation30 (del : PathDeletes E 30 31)
    (base : ∀ n ≤ 30, E n ≤ targetE n) (n : ℕ) : E n ≤ targetE n := by
  refine propagation (by decide : 9 ≤ 30) del base ?_ ?_ n <;>
    intro m t high congr <;> unfold targetE <;> split_ifs <;> omega

#print axioms bound51
#print axioms bound48
#print axioms propagation32
#print axioms propagation30

#print axioms gapOne
#print axioms gapThree
#print axioms gapTwo
#print axioms compareBySize
#print axioms permanentBySize
#print axioms data51
#print axioms data48
#print axioms data51strong

end Paper7.Transfer
