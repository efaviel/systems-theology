import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Scan

/-!
# Strict ascent in every suffix ending in two ones

The affine bound is preserved when the scan advances past a bit, with a
strict final inequality supplied by the last two adjacent ones. At the
beginning the prefix and both affine coefficients vanish. Consequently
a nonterminal one admits an improving deletion.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

set_option maxHeartbeats 4000000

theorem rank_pair (xs : List Bool) : 2 ≤ rank (xs ++ [true, true]) := by
  induction xs with
  | nil => norm_num
  | cons b xs ih =>
    cases b <;> simp only [List.cons_append, rank_true, rank_false] <;> linarith

theorem last_prior (S j P : ℚ) (hS : 0 < S) (hj : 0 < j) (hsum : S = P + 2 * j + 1) :
    prior S (j + 1) (P + j) [true] = -(j + 1) / (2 * S) := by
  simp only [prior, rank_nil, zero_add, add_zero, earlier, tri]
  field_simp
  rw [hsum]
  ring

theorem pair_bound (S j P L M : ℚ)
    (hS : 0 < S) (hj : 0 < j) (hP : 0 ≤ P) (hsum : S = P + 2 * j + 1)
    (hb : Blocked S j P L M [true, true]) :
    2 * L + (S - P - 1) * M < P * prior S j P [true, true] := by
  have ho := blocked_here S j P L M [true] hS hj (by decide) hb
  have ht := terminal_pair_pos S P j hP hj hsum
  have hl := last_prior S j P hS hj hsum
  have ht' :
      0 < P * earlier S (P - j * (j - 1) / 2) (tri j) (j + 2) 1 +
        2 * own S P j 2 + (P + 2 * j) * prior S (j + 1) (P + j) [true] := by
    rw [hl]
    unfold terminalPair at ht
    rw [earlier_mul] at ht
    linear_combination ht
  rw [prior]
  norm_num only [rank_true, rank_nil] at ho ⊢
  rw [show S - P - 1 = 2 * j by linarith]
  linarith only [ho, ht']

theorem suffix_bound (S : ℚ) (hS : 0 < S) (j P L M : ℚ) (xs : List Bool)
    (hj : 1 ≤ j) (hP : 0 ≤ P) (hsum : S = P + mass j (xs ++ [true, true]))
    (hb : Blocked S j P L M (xs ++ [true, true])) :
    rank (xs ++ [true, true]) * L + (S - P - 1) * M <
      P * prior S j P (xs ++ [true, true]) := by
  induction xs generalizing j P L M with
  | nil =>
    norm_num only [List.nil_append, rank_true, rank_nil] at hb ⊢
    simp only [List.nil_append, mass] at hsum
    exact pair_bound S j P L M hS (by linarith) hP (by linarith) hb
  | cons b xs ih =>
    let ys := xs ++ [true, true]
    have hr : 2 ≤ rank ys := rank_pair xs
    have hj' : 0 < j := by linarith
    have hC : 0 < tri j := by unfold tri; positivity
    have hn : ys ≠ [] := by simp [ys]
    have he : S = P + mass j (b :: ys) := hsum
    change Blocked S j P L M (b :: ys) at hb
    change rank (b :: ys) * L + (S - P - 1) * M < P * prior S j P (b :: ys)
    cases b with
    | false =>
      rw [mass] at he
      have hb' := blocked_zero S j P L M ys hS hj' (by linarith) hb
      have hrec := ih (j + 1) P _ _ (by linarith) hP he hb'
      have hz := zero_step S P 0 1 (tri j) (rank ys) hS hC (by linarith)
      have hzn : 0 ≤ zeroGain S P 0 1 (tri j) (rank ys) := by
        have hr1 : 0 < rank ys - 1 := by linarith
        have hr' : 0 < rank ys := by linarith
        unfold zeroGain
        positivity
      rw [sub_zero, earlier_mul, later_linear] at hz
      rw [rank_false, prior]
      change rank ys * (L + _) + (S - P - 1) * (M + _) <
        P * prior S (j + 1) P ys at hrec
      linarith only [hz, hzn, hrec]
    | true =>
      rw [mass] at he
      have hsum' : S = P + j + mass (j + 1) ys := by linarith
      have hb' := blocked_one S j P L M ys hS hj' hb
      have hrec := ih (j + 1) (P + j) _ _ (by linarith) (by positivity) hsum' hb'
      have hhere := blocked_here S j P L M ys hS hj' hn hb
      have hloc := one_step S P 0 1 j (rank ys + 1) hS hj' (by linarith)
      have hd : 1 - 1 ≤ S - P - (rank ys + 1) * j -
          (rank ys + 1) * (rank ys + 1 - 1) / 2 := by
        linarith only [hsum', mass_min (j + 1) ys]
      have hp := one_step_pos S P 0 1 j (rank ys + 1) hS hP (by norm_num)
        hj (by linarith) (by norm_num) hd
      dsimp only at hloc
      rw [sub_zero, earlier_mul, add_sub_cancel_right, later_linear] at hloc
      rw [rank_true, prior]
      change rank ys * (L + _) + (S - (P + j) - 1) * (M + _) <
        (P + j) * prior S (j + 1) (P + j) ys at hrec
      linarith only [hrec, hhere, hloc, hp]

theorem exists_scan_deletion (xs : List Bool) :
    let cs := xs ++ [true, true]
    let S := mass 1 cs
    ∃ u v : List Bool, v ≠ [] ∧ cs = u ++ true :: v ∧
      0 < scan (S - (1 + u.length)) 1 0 (u ++ false :: v) -
        (S - (1 + u.length)) / S * scan S 1 0 cs := by
  intro cs S
  have hr : 2 ≤ rank cs := rank_pair xs
  have hS : 0 < S := by
    have hh := mass_min 1 cs
    dsimp only [S]
    nlinarith only [hr, hh]
  by_contra! hf
  have hblocked : Blocked S 1 0 0 0 cs := by
    intro u v hv he
    simpa only [zero_mul, add_zero] using hf u v hv he
  have hbad := suffix_bound S hS 1 0 0 0 xs (by norm_num) (by norm_num)
    (by simp [S, cs]) hblocked
  simp at hbad

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta
