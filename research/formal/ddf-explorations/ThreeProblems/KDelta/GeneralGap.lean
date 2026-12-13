import KDelta.EndGap
import KDelta.Terminal11

/-!
# Single-bit ascent from the last two positions and the remaining mass

The affine induction allows a terminal gap as long as the contribution from
the final two ones and the intervening zeros is strictly positive.
-/

namespace ThreeProblems.KDelta

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

set_option maxHeartbeats 4000000

theorem general_bound (d : ℕ) (B S : ℚ) (hS : 0 < S) (j P L M : ℚ) (xs : List Bool)
    (hj : 1 ≤ j) (hP : 0 ≤ P) (hsum : S = P + mass j (xs ++ lastBlock d))
    (hpos : B < endNum (P + mass j xs) (j + xs.length) (d + 1) /
      (2 * (j + xs.length) * (j + xs.length + 2) * S))
    (hb : Blocked S j P L M (xs ++ lastBlock d)) :
    rank (xs ++ lastBlock d) * L + (S - P - (d + 1 : ℚ)) * M + B <
      P * prior S j P (xs ++ lastBlock d) := by
  induction xs generalizing j P L M with
  | nil =>
    simp only [List.nil_append, lastBlock_rank, lastBlock_mass] at hsum hb ⊢
    simp only [mass, List.length_nil, Nat.cast_zero, add_zero] at hpos
    rw [show S - P - (d + 1 : ℚ) = 2 * j by linarith]
    exact end_pair_bound S j P L M B d hS (by linarith) hsum hpos hb
  | cons b xs ih =>
    let ys := xs ++ lastBlock d
    have hr : 2 ≤ rank ys := rank_end xs d
    have hj' : 0 < j := by linarith
    have hC : 0 < tri j := by unfold tri; positivity
    have hn : ys ≠ [] := by simp [ys, lastBlock]
    have he : S = P + mass j (b :: ys) := hsum
    change Blocked S j P L M (b :: ys) at hb
    change rank (b :: ys) * L + (S - P - (d + 1 : ℚ)) * M + B < P * prior S j P (b :: ys)
    cases b with
    | false =>
      rw [mass] at he
      have hb' := blocked_zero S j P L M ys hS hj' (by linarith) hb
      have hp' : B < endNum (P + mass (j + 1) xs) (j + 1 + xs.length) (d + 1) /
          (2 * (j + 1 + xs.length) * (j + 1 + xs.length + 2) * S) := by
        simp only [mass, List.length_cons, Nat.cast_add, Nat.cast_one] at hpos
        rw [show j + 1 + xs.length = j + (xs.length + (1 : ℚ)) by ring]
        exact hpos
      have hrec := ih (j + 1) P _ _ (by linarith) hP he hp' hb'
      have hz := zero_step S P 0 (d + 1) (tri j) (rank ys) hS hC (by linarith)
      have hzn : 0 ≤ zeroGain S P 0 (d + 1) (tri j) (rank ys) := by
        have hr1 : 0 < rank ys - 1 := by linarith
        have hr' : 0 < rank ys := by linarith
        unfold zeroGain
        positivity
      rw [sub_zero, earlier_mul, later_linear] at hz
      rw [rank_false, prior]
      change rank ys * (L + _) + (S - P - (d + 1 : ℚ)) * (M + _) + B <
        P * prior S (j + 1) P ys at hrec
      linarith only [hz, hzn, hrec]
    | true =>
      rw [mass] at he
      have hsum' : S = P + j + mass (j + 1) ys := by linarith
      have hb' := blocked_one S j P L M ys hS hj' hb
      have hp' : B < endNum (P + j + mass (j + 1) xs) (j + 1 + xs.length) (d + 1) /
          (2 * (j + 1 + xs.length) * (j + 1 + xs.length + 2) * S) := by
        simp only [mass, List.length_cons, Nat.cast_add, Nat.cast_one] at hpos
        rw [show j + 1 + xs.length = j + (xs.length + (1 : ℚ)) by ring, add_assoc P j]
        exact hpos
      have hrec := ih (j + 1) (P + j) _ _ (by linarith) (by positivity) hsum' hp' hb'
      have hhere := blocked_here S j P L M ys hS hj' hn hb
      have hloc := one_step S P 0 (d + 1) j (rank ys + 1) hS hj' (by linarith)
      have hd : (d + 1 : ℚ) - 1 ≤ S - P - (rank ys + 1) * j -
          (rank ys + 1) * (rank ys + 1 - 1) / 2 := by
        linarith only [hsum', mass_end_min (j + 1) xs d]
      have hp := one_step_pos S P 0 (d + 1) j (rank ys + 1) hS hP (by norm_num)
        hj (by linarith) (by simp) hd
      dsimp only at hloc
      rw [sub_zero, earlier_mul, add_sub_cancel_right, later_linear] at hloc
      rw [rank_true, prior]
      change rank ys * (L + _) + (S - (P + j) - (d + 1 : ℚ)) * (M + _) + B <
        (P + j) * prior S (j + 1) (P + j) ys at hrec
      linarith only [hrec, hhere, hloc, hp]

theorem exists_gap_deletion (d : ℕ) (xs : List Bool)
    (hunblocked : ¬ Blocked (mass 1 (xs ++ lastBlock d)) 1 0 0 0 (xs ++ lastBlock d)) :
    let cs := xs ++ lastBlock d
    let S := mass 1 cs
    ∃ u v : List Bool, v ≠ [] ∧ cs = u ++ true :: v ∧
      0 < scan (S - (1 + u.length)) 1 0 (u ++ false :: v) -
        (S - (1 + u.length)) / S * scan S 1 0 cs := by
  intro cs S
  by_contra! hf
  have hblocked : Blocked S 1 0 0 0 cs := by
    intro u v hv he
    simpa only [zero_mul, add_zero] using hf u v hv he
  exact hunblocked hblocked

private theorem flip_at_position (u v : List Bool) :
    flipBitAt (u ++ true :: v) u.length = u ++ false :: v := by
  have hg : (u ++ true :: v)[u.length]? = some true := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have hd : (u ++ true :: v).drop (u.length + 1) = v := by
    have hl : (u ++ [true]).length = u.length + 1 := by simp
    rw [show u ++ true :: v = (u ++ [true]) ++ v by simp, ← hl, List.drop_left]
  rw [flipBitAt, List.take_left, hg, hd]
  simp

def HasDeletion (code : List Bool) : Prop :=
    ValidThresholdCode code ∧
    ∃ j : ℕ, 1 ≤ j ∧ j + 1 < code.length ∧ code[j]? = some true ∧
      (flipBitAt code j).length = code.length ∧ ValidThresholdCode (flipBitAt code j) ∧
      graphK (thresholdGraph code) < graphK (thresholdGraph (flipBitAt code j))

theorem unblocked_ascent (b : Bool) (xs : List Bool) (d : ℕ)
    (hunblocked : ¬ Blocked (mass 1 (xs ++ lastBlock d)) 1 0 0 0 (xs ++ lastBlock d)) :
    HasDeletion (b :: (xs ++ lastBlock d)) := by
  let code := b :: (xs ++ lastBlock d)
  change HasDeletion code
  unfold HasDeletion
  let cs := xs ++ lastBlock d
  have hl : cs.getLast? = some true := by
    rw [show cs = xs ++ lastBlock d from rfl,
      List.getLast?_append_of_ne_nil _ (by simp [lastBlock]), lastBlock,
      List.getLast?_cons_of_ne_nil (by simp [lastRun])]
    simp [lastRun]
  have hv : ValidThresholdCode code := by
    change ValidThresholdCode (b :: (xs ++ lastBlock d))
    exact ⟨by simp [lastBlock]; omega, by rw [List.getLast?_cons_of_ne_nil (by simp [lastBlock])]; exact hl⟩
  refine ⟨hv, ?_⟩
  obtain ⟨u, v, hn, he, hg⟩ := exists_gap_deletion d xs hunblocked
  change cs = u ++ true :: v at he
  let ys := u ++ false :: v
  have hvl : v.getLast? = some true := by
    rw [he, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_cons_of_ne_nil hn] at hl
    exact hl
  have hyl : ys.getLast? = some true := by
    rw [show ys = u ++ false :: v from rfl, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_cons_of_ne_nil hn]
    exact hvl
  have hlen : ys.length = cs.length := by simp [ys, he]
  have hv' : ValidThresholdCode (b :: ys) := by
    refine ⟨?_, ?_⟩
    · simpa only [List.length_cons, hlen] using (show 2 ≤ (b :: cs).length from hv.1)
    · rw [List.getLast?_cons_of_ne_nil (by simp [ys])]
      exact hyl
  have hs := mass_pos cs hl
  have hs' := mass_pos ys hyl
  have hy : mass 1 ys = mass 1 cs - (1 + u.length) := by
    rw [he]
    exact mass_delete 1 u v
  change 0 < scan (mass 1 cs - (1 + u.length)) 1 0 ys -
    (mass 1 cs - (1 + u.length)) / mass 1 cs * scan (mass 1 cs) 1 0 cs at hg
  rw [← hy, scan_value b ys hs', scan_value b cs hs, hlen] at hg
  have hlt : kemenyCode (b :: cs) < kemenyCode (b :: ys) := by
    have hprod : (mass 1 ys / mass 1 cs) *
        (mass 1 cs * (kemenyCode (b :: cs) - cs.length)) =
        mass 1 ys * (kemenyCode (b :: cs) - cs.length) := by field_simp
    rw [hprod] at hg
    exact lt_of_mul_lt_mul_left (by linarith only [hg]) hs'.le
  let j := u.length + 1
  have hec : code = (b :: u) ++ true :: v := by
    change b :: cs = _
    rw [he, List.cons_append]
  have hf : flipBitAt code j = b :: ys := by
    rw [hec]
    exact flip_at_position (b :: u) v
  have hnpos : 0 < v.length := List.length_pos_iff.mpr hn
  refine ⟨j, by dsimp [j]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hec]
    simp only [List.length_append, List.length_cons, j]
    omega
  · rw [hec]
    change ((b :: u) ++ true :: v)[(b :: u).length]? = some true
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  · rw [hf]
    change (b :: ys).length = (b :: cs).length
    simp only [List.length_cons, hlen]
  · rw [hf]
    exact hv'
  · rw [graphK_thresholdGraph_eq_kemenyCode code hv, hf,
      graphK_thresholdGraph_eq_kemenyCode _ hv']
    exact hlt

theorem mass_append (xs ys : List Bool) (j : ℚ) :
    mass j (xs ++ ys) = mass j xs + mass (j + xs.length) ys := by
  induction xs generalizing j with
  | nil => simp [mass]
  | cons b xs ih =>
    cases b <;> simp only [List.cons_append, mass, List.length_cons, Nat.cast_add, Nat.cast_one,
      ih, show j + 1 + xs.length = j + (xs.length + (1 : ℚ)) by ring]
    ring

theorem mass_nonneg (xs : List Bool) (j : ℚ) (hj : 0 ≤ j) : 0 ≤ mass j xs := by
  induction xs generalizing j with
  | nil => simp [mass]
  | cons b xs ih =>
    have hh := ih (j + 1) (by positivity)
    cases b <;> rw [mass] <;> positivity

theorem endNum_single_bit_ascent (b : Bool) (xs : List Bool) (d : ℕ)
    (hpos : 0 < endNum (mass 1 xs) (1 + xs.length) (d + 1)) :
    HasDeletion (b :: (xs ++ lastBlock d)) := by
  apply unblocked_ascent
  intro hblocked
  let cs := xs ++ lastBlock d
  let S := mass 1 cs
  have hr : 2 ≤ rank cs := rank_end xs d
  have hS : 0 < S := by
    have hh := mass_min 1 cs
    dsimp only [S]
    nlinarith only [hr, hh]
  have hbad := general_bound d 0 S hS 1 0 0 0 xs (by norm_num) (by norm_num)
    (by simp [S, cs]) (by rw [zero_add]; exact div_pos hpos (by positivity)) hblocked
  simp at hbad

/-- If the penultimate one is at i, the final one is at i+d+1, and all
earlier one-positions sum to P, then i(5d-3) ≤ 8P suffices. -/
theorem short_last_gap_ascent (b : Bool) (xs : List Bool) (d : ℕ)
    (hd : (1 + xs.length : ℚ) * (5 * (d : ℚ) - 3) ≤ 8 * mass 1 xs) :
    HasDeletion (b :: (xs ++ lastBlock d)) :=
  endNum_single_bit_ascent b xs d (endNum_pos _ _ d
    (mass_nonneg xs 1 (by norm_num)) (by positivity) hd)

/-- Every code with a one at index 1 and a distinct final block 101 has
an improving nonterminal one-deletion, with no condition on the middle. -/
theorem terminal101_single_bit_ascent (b : Bool) (xs : List Bool) :
    HasDeletion (b :: true :: (xs ++ [true, false, true])) := by
  change HasDeletion (b :: ((true :: xs) ++ lastBlock 1))
  apply unblocked_ascent
  intro hb
  let ys := xs ++ lastBlock 1
  let S := mass 1 (true :: ys)
  have hr : 2 ≤ rank ys := rank_end xs 1
  have he : S = 1 + mass 2 ys := by
    dsimp only [S]
    rw [mass, show (1 : ℚ) + 1 = 2 by norm_num]
  have hp := mass_nonneg xs 2 (by norm_num)
  have hs : S = 1 + mass 2 xs + (2 * (2 + xs.length) + 2) := by
    rw [he, show ys = xs ++ lastBlock 1 from rfl, mass_append, lastBlock_mass]
    push_cast
    ring
  have hS : 0 < S := by rw [hs]; positivity
  change Blocked S 1 0 0 0 (true :: ys) at hb
  have ht := blocked_one S 1 0 0 0 ys hS (by norm_num) hb
  have hhere := blocked_here S 1 0 0 0 ys hS (by norm_num) (by simp [ys, lastBlock]) hb
  norm_num only [zero_add, zero_mul, add_zero, one_mul, sub_self, zero_div, sub_zero] at ht hhere
  have hrec := general_bound 1 (-(1 : ℚ) / 2) S hS 2 1 _ _ xs (by norm_num)
    (by norm_num) he (by
      norm_num only [Nat.cast_one]
      simpa only [neg_div] using single_zero_budget S (1 + mass 2 xs) (2 + xs.length) hS (by positivity)
        (by positivity) hs) ht
  have hloc := one_step S 0 0 2 1 (rank ys + 1) hS (by norm_num) (by linarith)
  have hd : 1 ≤ S - (rank ys + 1) - (rank ys + 1) * (rank ys + 1 - 1) / 2 := by
    have hmin := mass_end_min 2 xs 1
    dsimp only at hmin
    rw [Nat.cast_one] at hmin
    change rank ys * 2 + rank ys * (rank ys - 1) / 2 + 1 ≤ mass 2 ys at hmin
    linarith only [he, hmin]
  have hp' := leading_one_budget S (rank ys + 1) (by linarith) hd
  dsimp only at hloc
  rw [sub_zero, earlier_mul, add_sub_cancel_right, later_linear] at hloc
  norm_num only [Nat.cast_one, zero_mul, zero_add, one_mul, add_zero, sub_self,
    zero_div, sub_zero] at hrec hloc
  linarith only [hrec, hhere, hloc, hp']

end ThreeProblems.KDelta



