import KDelta.Pair

/-!
# Signed obstruction for an arbitrary final zero run

Let the last two ones occur at i and i+z. Let P be the sum of positions of
all preceding ones. The sign of a single cubic-in-i polynomial is sufficient
to obtain a strict improvement by a one-deletion. In particular, it is
positive whenever 8P ≥ i(5z-8), including z = 1 without further assumptions.
-/

namespace ThreeProblems.KDelta

set_option maxHeartbeats 5000000

def lastRun (d : ℕ) := List.replicate d false ++ [true]
def lastBlock (d : ℕ) := true :: lastRun d

@[simp] theorem lastRun_rank (d : ℕ) : rank (lastRun d) = 1 := by
  induction d with
  | zero => simp [lastRun]
  | succ d ih =>
    rw [show lastRun (d + 1) = false :: lastRun d by simp [lastRun, List.replicate_succ]]
    exact (rank_false _).trans ih

@[simp] theorem lastBlock_rank (d : ℕ) : rank (lastBlock d) = 2 := by
  norm_num [lastBlock]

@[simp] theorem lastRun_mass (j : ℚ) (d : ℕ) : mass j (lastRun d) = j + d := by
  induction d generalizing j with
  | zero => simp [lastRun, mass]
  | succ d ih =>
    rw [show lastRun (d + 1) = false :: lastRun d by simp [lastRun, List.replicate_succ],
      mass, ih]
    push_cast
    ring

@[simp] theorem lastBlock_mass (j : ℚ) (d : ℕ) :
    mass j (lastBlock d) = 2 * j + (d + 1 : ℚ) := by
  rw [lastBlock, mass, lastRun_mass]
  ring

theorem rank_end (xs : List Bool) (d : ℕ) : 2 ≤ rank (xs ++ lastBlock d) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    cases b <;> simp only [List.cons_append, rank_true, rank_false] <;> linarith

theorem mass_end_min (j : ℚ) (xs : List Bool) (d : ℕ) :
    let r := rank (xs ++ lastBlock d)
    r * j + r * (r - 1) / 2 + d ≤ mass j (xs ++ lastBlock d) := by
  induction xs generalizing j with
  | nil => simp only [List.nil_append, lastBlock_rank, lastBlock_mass]; linarith
  | cons b xs ih =>
    have hh := ih (j + 1)
    dsimp only at hh
    cases b <;> simp only [List.cons_append, rank_false, rank_true, mass]
    · linarith [rank_end xs d]
    · linarith

theorem lastRun_prior (S j P : ℚ) (d : ℕ)
    (hS : 0 < S) (hj : 0 < j) (hsum : S = P + (j + d)) :
    prior S j P (lastRun d) = -(j + d) * (4 * d + j) / (2 * S * j) := by
  induction d generalizing j with
  | zero =>
    simp only [lastRun, List.replicate_zero, List.nil_append, prior, earlier, tri,
      rank_nil, Nat.cast_zero, zero_add, add_zero] at hsum ⊢
    field_simp
    rw [hsum]
    ring
  | succ d ih =>
    rw [show lastRun (d + 1) = false :: lastRun d by simp [lastRun, List.replicate_succ],
      prior, lastRun_rank]
    push_cast at hsum ⊢
    rw [ih (j + 1) (by positivity) (by linarith)]
    unfold earlier tri
    field_simp
    rw [hsum]
    ring

/-- A sufficient test for an improving deletion. It depends only on three
summaries of the positions of the ones. -/
def endNum (P i z : ℚ) : ℚ :=
  -8 * i ^ 3 * z + 14 * i ^ 3 - 5 * i ^ 2 * P * z + 23 * i ^ 2 * P -
    8 * i ^ 2 * z ^ 2 + 14 * i ^ 2 * z + 8 * i * P ^ 2 -
    4 * i * P * z ^ 2 + 26 * i * P * z + 8 * P ^ 2 * z + 4 * P * z ^ 2

theorem endNum_pos (P i : ℚ) (d : ℕ) (hP : 0 ≤ P) (hi : 0 < i)
    (hd : i * (5 * (d : ℚ) - 3) ≤ 8 * P) : 0 < endNum P i (d + 1) := by
  cases d with
  | zero =>
    unfold endNum
    ring_nf
    positivity
  | succ d =>
    push_cast at hd ⊢
    let u := 8 * P - i * (5 * ((d : ℚ) + 1) - 3)
    have hu : 0 ≤ u := sub_nonneg.mpr hd
    have hh : P = (u + i * (5 * ((d : ℚ) + 1) - 3)) / 8 := by dsimp [u]; ring
    rw [hh]
    unfold endNum
    ring_nf
    positivity

theorem end_pair_bound (S j P L M B : ℚ) (d : ℕ)
    (hS : 0 < S) (hj : 0 < j) (hsum : S = P + (2 * j + (d + 1 : ℚ)))
    (hpos : B < endNum P j (d + 1) / (2 * j * (j + 2) * S))
    (hb : Blocked S j P L M (lastBlock d)) :
    2 * L + 2 * j * M + B < P * prior S j P (lastBlock d) := by
  have ho := blocked_here S j P L M (lastRun d) hS hj
    (by simp [lastRun]) hb
  have hl := lastRun_prior S (j + 1) (P + j) d hS (by positivity) (by linarith)
  have ht :
      B < P * earlier S (P - j * (j - 1) / 2) (tri j) (j + 2) 1 +
        2 * own S P j 2 + (P + 2 * j) * prior S (j + 1) (P + j) (lastRun d) := by
    rw [hl]
    apply lt_of_lt_of_eq hpos
    unfold earlier own scaled tri endNum
    field_simp
    rw [hsum]
    ring
  rw [lastBlock, prior]
  norm_num only [lastRun_rank] at ho ⊢
  linarith only [ho, ht]

theorem single_zero_budget (S P i : ℚ) (hS : 0 < S) (hP : 0 ≤ P) (hi : 0 < i)
    (hs : S = P + (2 * i + 2)) :
    -(1 : ℚ) / 2 < endNum P i 2 / (2 * i * (i + 2) * S) := by
  rw [lt_div_iff₀ (by positivity)]
  rw [← sub_pos, hs]
  unfold endNum
  ring_nf
  positivity

theorem leading_one_budget (S r : ℚ) (hr : 3 ≤ r)
    (hd : 1 ≤ S - r - r * (r - 1) / 2) :
    (1 : ℚ) / 2 < oneGain S 0 0 2 1 r := by
  have h : 0 < r := by linarith
  have heq : oneGain S 0 0 2 1 r = (2 * S - r - 3) / (r * (r + 1)) := by
    unfold oneGain oneCore tri
    norm_num
    field_simp
    ring
  rw [heq, lt_div_iff₀ (by positivity)]
  nlinarith

end ThreeProblems.KDelta
