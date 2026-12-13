import KDelta.GeneralGap

/-!
# Quantitative use of the leading one

For a tail with a leading one followed by an arbitrary middle and a distinct
last block, include the first step's positive contribution in the comparison.
The resulting sufficient condition uses only the positions of the last two
ones, the count of the ones, and their total mass. Sum-of-squares certificates
below specialize this comparison to the final blocks 1001 and 10001.
-/

namespace ThreeProblems.KDelta

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

/-- Cleared numerator of the leading step plus the final segment. -/
def combinedNum (P i z r : ℚ) : ℚ :=
  let S := P + (2 * i + z)
  (2 * S - r - 1 - z) * (2 * i * (i + 2) * S) + r * (r + 1) * endNum P i z

theorem combined_budget (S P i z r : ℚ) (hr : 3 ≤ r) (hi : 0 < i) (hS : 0 < S)
    (hs : S = P + (2 * i + z)) (h : 0 < combinedNum P i z r) :
    -oneGain S 0 0 z 1 r < endNum P i z / (2 * i * (i + 2) * S) := by
  have hr' : 0 < r := by linarith
  have he : oneGain S 0 0 z 1 r = (2 * S - r - 1 - z) / (r * (r + 1)) := by
    unfold oneGain oneCore tri
    norm_num
    field_simp
    ring
  rw [he]
  field_simp
  dsimp only [combinedNum] at h
  rw [hs]
  linarith only [h]

theorem combined_ascent (b : Bool) (xs : List Bool) (d : ℕ)
    (hnum : 0 < combinedNum (1 + mass 2 xs) (2 + xs.length) (d + 1)
      (rank (xs ++ lastBlock d) + 1)) :
    HasDeletion (b :: true :: (xs ++ lastBlock d)) := by
  change HasDeletion (b :: ((true :: xs) ++ lastBlock d))
  apply unblocked_ascent
  intro hb
  let ys := xs ++ lastBlock d
  let S := mass 1 (true :: ys)
  have hr : 2 ≤ rank ys := rank_end xs d
  have he : S = 1 + mass 2 ys := by
    dsimp only [S]
    rw [mass, show (1 : ℚ) + 1 = 2 by norm_num]
  have hp := mass_nonneg xs 2 (by norm_num)
  have hs : S = 1 + mass 2 xs + (2 * (2 + xs.length) + (d + 1 : ℚ)) := by
    rw [he, show ys = xs ++ lastBlock d from rfl, mass_append, lastBlock_mass]
    ring
  have hS : 0 < S := by rw [hs]; positivity
  change Blocked S 1 0 0 0 (true :: ys) at hb
  have ht := blocked_one S 1 0 0 0 ys hS (by norm_num) hb
  have hhere := blocked_here S 1 0 0 0 ys hS (by norm_num) (by simp [ys, lastBlock]) hb
  norm_num only [zero_add, zero_mul, add_zero, one_mul, sub_self, zero_div, sub_zero] at ht hhere
  have hm := combined_budget S (1 + mass 2 xs) (2 + xs.length) (d + 1) (rank ys + 1)
    (by linarith) (by positivity) hS hs hnum
  have hrec := general_bound d (-oneGain S 0 0 (d + 1) 1 (rank ys + 1)) S hS
    2 1 _ _ xs (by norm_num) (by norm_num) he hm ht
  have hloc := one_step S 0 0 (d + 1) 1 (rank ys + 1) hS (by norm_num) (by linarith)
  dsimp only at hloc
  rw [sub_zero, earlier_mul, add_sub_cancel_right, later_linear] at hloc
  norm_num only [zero_mul, zero_add, one_mul, add_zero, sub_self, zero_div, sub_zero] at hrec hloc
  linarith only [hrec, hhere, hloc]

theorem rank_append (xs ys : List Bool) : rank (xs ++ ys) = rank xs + rank ys := by
  simp [rank, List.count_append]

theorem rank_le_length (xs : List Bool) : rank xs ≤ xs.length := by
  unfold rank
  exact_mod_cast (List.count_le_length (a := true) (l := xs))

theorem leading_prefix_mass (xs : List Bool) :
    (rank xs + 2) * (rank xs + 1) / 2 ≤ 1 + mass 2 xs := by
  linarith only [mass_min 2 xs]

private theorem two_zero_sos (x y u : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    let r := x + 3
    let i := y + 1
    0 < combinedNum ((r - 1) * (r - 2) / 2 + u) i 3 r := by
  intro r i
  let q := 4 * i ^ 2 - (r ^ 2 + 19 * r - 40) * i / 4 - 29 - 5 * (r - 3)
  apply lt_of_le_of_lt (sq_nonneg q)
  rw [← sub_pos]
  dsimp only [combinedNum, endNum, q, i, r]
  ring_nf
  positivity

private theorem three_zero_sos (x y u : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    let r := x + 9
    let i := y + (r - 1)
    0 < combinedNum ((r - 1) * (r - 2) / 2 + u) i 4 r := by
  intro r i
  let q := 4 * i ^ 2 - (5 * r ^ 2 + 23 * r - 46) * i / 4 -
    (30 * x ^ 2 + 483 * x + 1854)
  apply lt_of_le_of_lt (sq_nonneg q)
  rw [← sub_pos]
  dsimp only [combinedNum, endNum, q, i, r]
  ring_nf
  positivity

/-- All creation codes with a leading one in the tail and a separate
terminal 1001 block admit a legal improving deletion. -/
theorem terminal1001_single_bit_ascent (b : Bool) (xs : List Bool) :
    HasDeletion (b :: true :: (xs ++ [true, false, false, true])) := by
  change HasDeletion (b :: true :: (xs ++ lastBlock 2))
  apply combined_ascent
  rw [rank_append, lastBlock_rank]
  have h := two_zero_sos (rank xs) (1 + xs.length)
    (1 + mass 2 xs - (rank xs + 2) * (rank xs + 1) / 2)
    (rank_nonneg xs) (by positivity) (sub_nonneg.mpr (leading_prefix_mass xs))
  dsimp only at h
  convert h using 2 <;> push_cast <;> ring

/-- The same conclusion holds for a terminal 10001 block once the tail
contains at least nine ones. Six of them must be in the middle xs. -/
theorem terminal10001_single_bit_ascent (b : Bool) (xs : List Bool)
    (hr : 6 ≤ xs.count true) :
    HasDeletion (b :: true :: (xs ++ [true, false, false, false, true])) := by
  change HasDeletion (b :: true :: (xs ++ lastBlock 3))
  apply combined_ascent
  rw [rank_append, lastBlock_rank]
  have hr' : (6 : ℚ) ≤ rank xs := by unfold rank; exact_mod_cast hr
  have h := three_zero_sos (rank xs - 6) (xs.length - rank xs)
    (1 + mass 2 xs - (rank xs + 2) * (rank xs + 1) / 2)
    (sub_nonneg.mpr hr') (sub_nonneg.mpr (rank_le_length xs))
    (sub_nonneg.mpr (leading_prefix_mass xs))
  dsimp only at h
  convert h using 2 <;> push_cast <;> ring

end ThreeProblems.KDelta
