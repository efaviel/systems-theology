import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.PackedBound

/-!
# Summing the local bounds for a long initial run

The function allowance below records the accumulated lower bound through
all gaps of height less than y. Its second term vanishes at both ends.
It accounts for the larger weights of the earlier zero positions, whose
reciprocal products are larger than those of the later positions.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 5000000

def localBound (Q H q h y : ℚ) : ℚ :=
  Q * (5 * (H - y - 1) - (y - Q)) / 2 - (Q - 4 * q) * H * h / q -
    Q * y * h * (H - y - 1 + 1) / (q * (q - 1))

def allowance (Q H q h y : ℚ) : ℚ :=
  (H - Q - 1) * (y - Q) / y +
    3 * Q * (y - Q) * (H - y) / (2 * (y - 1) * y) -
    (Q - 4 * q) * H * h * (y - Q) / (q * Q * y) -
    h * (y - Q) * (2 * (H - Q) - (y - Q) + 1) / (2 * q * (q - 1))

def summedBound (Q H q h : ℚ) : ℚ :=
  let G := H - Q
  G * (G - 1) / H - (1 - 4 * q / Q) * h * G / q -
    h * G * (G + 1) / (2 * q * (q - 1))

theorem allowance_step (Q H q h y : ℚ)
    (hQ : 1 < Q) (hq : 1 < q) (hh : 0 ≤ h) (hy : Q ≤ y) (hH : y ≤ H) :
    allowance Q H q h (y + 1) - allowance Q H q h y ≤
      localBound Q H q h y / (y * (y + 1)) := by
  have hq' : 0 < q := by linarith
  have hQ' : 0 < Q := by linarith
  have hy' : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hc : 0 ≤ y - Q := by linarith
  have he : 0 ≤ H - y := by linarith
  have hd : 0 < y + 1 - Q := by linarith
  rw [← sub_nonneg]
  have hid : localBound Q H q h y / (y * (y + 1)) -
      (allowance Q H q h (y + 1) - allowance Q H q h y) =
      3 * Q * (y - Q) * (H - y) / ((y - 1) * y * (y + 1)) +
      h * (H - y) * (y + 1 - Q) / (q * (q - 1) * (y + 1)) := by
    unfold allowance localBound
    rw [add_sub_cancel_right]
    field_simp
    ring
  rw [hid]
  positivity

theorem allowance_end (Q H q h : ℚ)
    (hQ : 1 < Q) (hH : 1 < H) (hq : 1 < q) :
    allowance Q H q h H = summedBound Q H q h := by
  have hq' : 0 < q := by linarith
  have hQ' : 0 < Q := by linarith
  have hH' : 0 < H := by linarith
  have hq1 : 0 < q - 1 := by linarith
  dsimp only [allowance, summedBound]
  rw [sub_self, mul_zero, zero_div]
  field_simp
  ring

private theorem accumulated (Q H K C q h S : ℚ) (gs : List Gap) (y M : ℚ)
    (hQ : 1 < Q) (hH : 1 < H) (hC : 0 ≤ C) (hq : 1 < q) (hh : 0 ≤ h)
    (hgs : ∀ (n : ℕ) (g : Gap), gs[n]? = some g →
      g.h = y + n ∧ missing g = M + ((gs.take n).map gapPos).sum ∧
      Q ≤ g.h ∧ g.h ≤ H ∧ g.r * (g.h - Q) ≤ excess Q g.h (missing g) ∧
      localBound Q H q h g.h ≤ g.h * (g.h + 1) *
        (gapCorrection S (H - K) g - charge Q H K C g)) :
    account Q H K C (y + gs.length) (M + (gs.map gapPos).sum) +
        allowance Q H q h (y + gs.length) - (account Q H K C y M + allowance Q H q h y) ≤
      (gs.map (gapCorrection S (H - K))).sum := by
  induction gs generalizing y M with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hgs 0 g (by simp)
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.cast_zero, add_zero] at h1 h2
    have hbase := account_le Q H K C g hC (by linarith) (by linarith) h5
    have hmargin := allowance_step Q H q h g.h hQ hq hh h3 h4
    have hg : 0 < g.h := by linarith
    have hdiv := (div_le_iff₀' (by positivity : 0 < g.h * (g.h + 1))).mpr h6
    rw [h1, h2] at hbase
    have hstep := hmargin.trans hdiv
    rw [h1] at hstep
    have ht := ih (y + 1) (M + gapPos g) (by
      intro n t hn
      obtain ⟨ha, hb, hc⟩ := hgs (n + 1) t (by simpa using hn)
      rw [Nat.cast_add, Nat.cast_one] at ha
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at hb
      exact ⟨by rw [ha]; ring, by rw [hb]; ring, hc⟩)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [show y + ((gs.length : ℚ) + 1) = y + 1 + gs.length by ring, ← add_assoc M]
    linarith only [ht, hbase, hstep]

/-- The packed suffix contribution and the sum of the local bounds. -/
theorem packed_sum (Q H K C q h : ℚ) (gs : List Gap)
    (hQ : 1 < Q) (hH : 1 < H) (hK : 1 < K) (hC : 0 ≤ C)
    (hq : 1 < q) (hh : 0 ≤ h) (hlen : Q + gs.length = H)
    (hgs : ∀ (n : ℕ) (g : Gap), gs[n]? = some g →
      g.h = Q + n ∧ missing g = ((gs.take n).map gapPos).sum ∧
      Q ≤ g.h ∧ g.h ≤ H ∧ g.r * (g.h - Q) ≤ excess Q g.h (missing g) ∧
      localBound Q H q h g.h ≤ g.h * (g.h + 1) *
        (gapCorrection (tri (H - 1) - (gs.map gapPos).sum) (H - K) g - charge Q H K C g)) :
    let M := (gs.map gapPos).sum
    let S := tri (H - 1) - M
    let j := H - K
    j * (3 / 2 - K / (H * (H - 1))) + C * excess Q H M + summedBound Q H q h ≤
      Q / 2 + zeroTerm (S - j) (tri (j - 1) - M) (K - 1) (H - 1) +
      (gs.map (gapCorrection S j)).sum := by
  dsimp only
  have ht := accumulated Q H K C q h (tri (H - 1) - (gs.map gapPos).sum)
    gs Q 0 hQ hH hC hq hh (by simpa only [zero_add] using hgs)
  have ha : account Q H K C Q 0 = 0 := by simp [account, excess]
  have hz : allowance Q H q h Q = 0 := by simp [allowance]
  rw [hlen, zero_add, ha, hz, zero_add, sub_zero, allowance_end Q H q h hQ hH hq] at ht
  have hi := packed_identity Q H K C (gs.map gapPos).sum hH hK
  dsimp only at hi
  linarith only [ht, hi]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

