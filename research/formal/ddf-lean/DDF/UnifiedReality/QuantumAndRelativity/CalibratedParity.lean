import DDF.UnifiedReality.QuantumAndRelativity.PairedRecordResponse

/-!
# One missing direction in a calibrated four-outcome qubit measurement

The four responses are scaled centered probabilities  √3 (4p - 1).
The fixed X and Z coefficients are signs. The four remaining Y coefficients
are in [-1,1] by positivity and sum to zero by normalization.
A coefficient at either endpoint gives an effect of rank one. Otherwise
the effect has rank two. See the paired measurement note for the derivation.
-/

set_option autoImplicit false

namespace DDF.UnifiedReality.QuantumAndRelativity.CalibratedParity
noncomputable section

structure Table where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : |a| ≤ 1
  hb : |b| ≤ 1
  hc : |c| ≤ 1
  hd : |d| ≤ 1
  norm : a + b + c + d = 0

/-- The coordinates are the Bloch vector, with labels ++, +-, -+, --. -/
def read (M : Table) (x y z : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (x + z + M.a*y, -x + z + M.b*y, x - z + M.c*y, -x - z + M.d*y)

def contrast (M : Table) := (M.a + M.d) / 2

theorem real_plane (M N : Table) (x z : ℝ) : read M x 0 z = read N x 0 z := by
  simp [read]

def parity (p : ℝ × ℝ × ℝ × ℝ) := (p.1 - p.2.1 - p.2.2.1 + p.2.2.2)/4

theorem observed (M : Table) (x y z : ℝ) : parity (read M x y z) = contrast M * y := by
  simp only [parity, read, contrast]
  linear_combination -y/4 * M.norm

def inside (x y z : ℝ) : Prop := x^2 + y^2 + z^2 ≤ 1

def complete (M : Table) : Prop :=
  ∀ x y z u v w : ℝ, inside x y z → inside u v w →
    read M x y z = read M u v w → x = u ∧ y = v ∧ z = w

private theorem small (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ((b-a)/8)^2 ≤ 1/16 := by
  have h : |(b-a)/8| ≤ 1/4 := abs_le.mpr
    ⟨by linarith [(abs_le.mp ha).2,(abs_le.mp hb).1],
     by linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]⟩
  have h' := sq_le_sq.mpr (show |(b-a)/8| ≤ |(1:ℝ)/4| by rwa [abs_of_pos (by norm_num : (0:ℝ)<1/4)])
  linarith

/-- A single parity contrast on +Y detects informational completeness. -/
theorem complete_iff (M : Table) : complete M ↔ contrast M ≠ 0 := by
  constructor
  · intro h h0
    have good : inside ((M.b-M.a)/8) (1/4) ((M.c-M.a)/8) := by
      unfold inside
      linarith [small M.a M.b M.ha M.hb, small M.a M.c M.ha M.hc]
    have same : read M ((M.b-M.a)/8) (1/4) ((M.c-M.a)/8) = read M 0 0 0 := by
      unfold contrast at h0
      simp only [read, Prod.mk.injEq]
      exact ⟨by linarith [M.norm], by linarith [M.norm], by linarith [M.norm], by linarith [M.norm]⟩
    have bad := (h _ _ _ _ _ _ good (by norm_num [inside]) same).2.1
    norm_num at bad
  · intro hc x y z u v w _ _ h
    have hp := congrArg parity h
    rw [observed, observed] at hp
    have eq := mul_left_cancel₀ hc hp
    subst v
    simp only [read, Prod.mk.injEq] at h
    exact ⟨by linarith [h.1,h.2.1], rfl, by linarith [h.1,h.2.1]⟩

open scoped Classical in
def rankCost (a : ℝ) : ℕ := if a = 1 ∨ a = -1 then 1 else 2

def cost (M : Table) := rankCost M.a + rankCost M.d + (rankCost M.b + rankCost M.c)

private theorem pair_bound (a b : ℝ) (h : a + b ≠ 0)
    (hp : a + b ≠ 2) (hn : a + b ≠ -2) :
    3 ≤ rankCost a + rankCost b := by
  unfold rankCost
  split_ifs with p q <;> try omega
  rcases p with p|p <;> rcases q with q|q <;> exfalso <;> first
    | exact h (by linarith)
    | exact hp (by linarith)
    | exact hn (by linarith)

/-- At an intermediate nonzero contrast, each parity pair costs at least three. -/
theorem at_least_six (M : Table) (h : contrast M ≠ 0) (h' : |contrast M| < 1) :
    6 ≤ cost M := by
  obtain ⟨lo, hi⟩ := abs_lt.mp h'
  unfold contrast at lo hi h
  exact Nat.add_le_add
    (pair_bound M.a M.d (by intro hz; apply h; linarith) (by linarith) (by linarith))
    (pair_bound M.b M.c (by intro hz; apply h; linarith [M.norm])
      (by linarith [M.norm]) (by linarith [M.norm]))

private theorem rank_neg (z : ℝ) : rankCost (-z) = rankCost z := by
  simp only [rankCost, neg_eq_iff_eq_neg, neg_neg, or_comm]

/-- The cost bound is attained on both halves of the open interval. -/
theorem attainable (g : ℝ) (h : |g| ≤ 1) :
    ∃ M, contrast M = g ∧ cost M = if g = 0 ∨ |g| = 1 then 4 else 6 := by
  have ht : |2*|g|-1| ≤ 1 := abs_le.mpr ⟨by linarith [abs_nonneg g], by linarith⟩
  let t := 2*|g|-1
  have rt : rankCost t = if g = 0 ∨ |g| = 1 then 1 else 2 := by
    have he : (t = 1 ∨ t = -1) ↔ g = 0 ∨ |g| = 1 := by
      dsimp [t]
      rw [← abs_eq_zero (a := g)]
      constructor <;> rintro (e|e) <;> first | left; linarith | right; linarith
    simp only [rankCost, he]
  have r1 : rankCost 1 = 1 := by simp [rankCost]
  rcases le_total 0 g with hg|hg
  · refine ⟨⟨1,-1,-t,t,by norm_num,by norm_num,by simpa using ht,ht,by ring⟩,?_,?_⟩
    · simp [contrast,t,abs_of_nonneg hg]
    · simp only [cost,rank_neg,r1,rt]
      split <;> rfl
  · refine ⟨⟨-1,1,t,-t,by norm_num,by norm_num,ht,by simpa using ht,by ring⟩,?_,?_⟩
    · simp [contrast,t,abs_of_nonpos hg]
    · simp only [cost,rank_neg,r1,rt]
      split <;> rfl

/-- Exact rank sum minimized over all completions with this contrast. -/
theorem minimum (g : ℝ) (h : |g| ≤ 1) :
    IsLeast {n : ℕ | ∃ M, contrast M = g ∧ cost M = n}
      (if g = 0 ∨ |g| = 1 then 4 else 6) := by
  refine ⟨attainable g h, ?_⟩
  rintro n ⟨M,rfl,rfl⟩
  split
  · have ge (x : ℝ) : 1 ≤ rankCost x := by unfold rankCost; split <;> omega
    unfold cost
    have := ge M.a
    have := ge M.b
    have := ge M.c
    have := ge M.d
    omega
  · rename_i h'
    exact at_least_six M (fun e => h' (Or.inl e))
      (lt_of_le_of_ne h (fun e => h' (Or.inr e)))

end
end DDF.UnifiedReality.QuantumAndRelativity.CalibratedParity
