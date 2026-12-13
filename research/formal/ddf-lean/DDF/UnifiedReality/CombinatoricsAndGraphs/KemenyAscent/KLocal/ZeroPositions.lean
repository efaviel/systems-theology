import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

/-!
# The zero-position formula for threshold-graph Kemeny constants

Write S for the sum of the one positions, R for their count, N for the
terminal position. At a zero in position z let P be the sum of the preceding
one positions and r the count of the remaining ones. The dual of the usual
one-position telescope expresses

  S (graphK - N + 1/2 - 2/(N+1)) = -R(R+3)/4 + ∑ zeroTerm S P r (z+r).

A zero increases the denominator coordinate by one. A one preserves it.
This makes the formula useful for comparing two widely separated flips.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

set_option maxHeartbeats 3000000

def tri (k : ℚ) : ℚ := k * (k + 1) / 2

def zeroTerm (S P r h : ℚ) : ℚ :=
  2 * (P * S - (P - tri r) ^ 2) / (r * h * (h + 1))

def potential (S j r P : ℚ) : ℚ :=
  2 * P * (S - P) / (r * j) -
    2 * (P * S - (P - tri r) ^ 2) / (r * (j + r)) +
    P / 2 - (3 * r ^ 2 + 5 * r) / 4

theorem zero_step (S j r P : ℚ) (hS : 0 < S) (hj : 0 < j) (hr : 0 < r) :
    S * (2 * P * (2 * S - 2 * P) / (2 * S * r) * (1 / j - 1 / (j + 1))) =
      potential S j r P - potential S (j + 1) r P + zeroTerm S P r (j + r) := by
  unfold potential zeroTerm
  rw [show j + 1 + r = j + r + 1 by ring]
  field_simp
  ring

theorem one_step (S j r P : ℚ) (hS : 0 < S) (hj : 0 < j) (hr : 1 < r) :
    let w := 2 * P - j * (j - 1)
    S * (w * (2 * S - w) / (2 * S * (j + r)) * (1 / j - 1 / (j + 1)) - 1 / (j + r)) =
      potential S j r P - potential S (j + 1) (r - 1) (P + j) := by
  have hr1 : 0 < r - 1 := by linarith
  have hr0 : 0 < r := by linarith
  dsimp only [potential, tri]
  rw [show j + 1 + (r - 1) = j + r by ring]
  field_simp
  ring

theorem terminal_step (S j : ℚ) (hS : 0 < S) (hj : 0 < j) :
    let w := 2 * (S - j) - j * (j - 1)
    S * (w * (2 * S - w) / (2 * S * (j + 1)) * (1 / j - 1 / (j + 1)) - 1 / (j + 1)) =
      potential S j 1 (S - j) - S / 2 + 2 * S / (j + 1) := by
  dsimp only [potential, tri]
  field_simp
  ring

/-- Zero contribution of a block, with its initial index, remaining count
and preceding sum supplied by the caller. -/
def zeroSum (S : ℚ) (j r P : ℕ) : List Bool → ℚ
  | [] => 0
  | false :: xs => zeroTerm S P r ((j : ℚ) + r) + zeroSum S (j+1) r P xs
  | true :: xs => zeroSum S (j+1) (r-1) (P+j) xs

private theorem count_pos (xs : List Bool) (h : xs.getLast? = some true) :
    0 < xs.count true :=
  List.count_pos_iff.mpr (List.mem_of_getLast? h)

theorem zero_loop (S : ℚ) (j P : ℕ) (xs : List Bool) (hS : 0 < S)
    (hj : 0 < j) (hlast : xs.getLast? = some true)
    (hvol : 2 * S = ((2 * P + codeVolumeFrom j xs : ℕ) : ℚ)) :
    S * kemenyLoop (2*S) j (xs.count true) P xs =
      potential S j (xs.count true) P - S / 2 + 2*S / ((j : ℚ) + xs.length) +
        zeroSum S j (xs.count true) P xs := by
  induction xs generalizing j P with
  | nil => simp at hlast
  | cons b xs ih =>
    have hjQ : 0 < (j : ℚ) := by exact_mod_cast hj
    by_cases hxs : xs = []
    · subst xs
      cases b with
      | false => simp at hlast
      | true =>
        have heq : (P : ℚ) = S - j := by
          simp [codeVolumeFrom] at hvol
          linarith
        simpa [kemenyLoop, kemenyStep, zeroSum, heq] using terminal_step S j hS hjQ
    have hrest : xs.getLast? = some true := by
      simpa only [List.getLast?_cons_of_ne_nil hxs] using hlast
    have hr : 0 < xs.count true := count_pos xs hrest
    have hrQ : 0 < (xs.count true : ℚ) := by exact_mod_cast hr
    have hlen : (j : ℚ) + (xs.length + 1 : ℕ) = ((j+1 : ℕ) : ℚ) + xs.length := by
      push_cast
      ring
    cases b with
    | false =>
      have hv : 2*S = ((2*P + codeVolumeFrom (j+1) xs : ℕ) : ℚ) := by
        simpa [codeVolumeFrom] using hvol
      have hi := ih (j+1) P (by omega) hrest hv
      have hs : S * kemenyStep (2*S) j (xs.count true) P false =
          potential S j (xs.count true) P - potential S (j+1 : ℕ) (xs.count true) P +
            zeroTerm S P (xs.count true) ((j : ℚ) + xs.count true) := by
        simpa [kemenyStep] using zero_step S j (xs.count true) P hS hjQ hrQ
      simp only [kemenyLoop, zeroSum, List.count_cons, List.length_cons,
        Bool.false_eq_true, ↓reduceIte, Bool.false_beq, Bool.not_true, Nat.add_zero]
      rw [mul_add, hs, hi, hlen]
      ring
    | true =>
      have hv : 2*S = ((2*(P+j) + codeVolumeFrom (j+1) xs : ℕ) : ℚ) := by
        simp only [codeVolumeFrom, ↓reduceIte, Nat.cast_add, Nat.cast_mul] at hvol ⊢
        linear_combination hvol
      have hi := ih (j+1) (P+j) (by omega) hrest hv
      have hs : S * kemenyStep (2*S) j (xs.count true + 1) P true =
          potential S j (xs.count true + 1 : ℕ) P -
            potential S (j+1 : ℕ) (xs.count true) (P+j : ℕ) := by
        simpa [kemenyStep] using one_step S j ((xs.count true : ℚ) + 1) P hS hjQ (by linarith)
      simp only [kemenyLoop, zeroSum, List.count_cons, List.length_cons,
        ↓reduceIte, beq_self_eq_true, Nat.add_sub_cancel]
      rw [mul_add, hs, hi, hlen]
      ring



private theorem initial_value (S R : ℚ) (hR : 0 < R) :
    potential S 1 R 0 = -R * (R + 3) / 4 := by
  dsimp only [potential, tri]
  rw [show 1 + R = R + 1 by ring]
  field_simp
  ring

/-- Formula for the actual random-walk Kemeny constant of every valid code. -/
theorem graphK_zero_positions (code : List Bool) (hv : ValidThresholdCode code) :
    let S : ℚ := (onePositionsFrom 1 code.tail).sum
    let R : ℚ := code.tail.count true
    let N : ℚ := code.tail.length
    S * (graphK (thresholdGraph code) - N + 1 / 2 - 2 / (N + 1)) =
      -R * (R + 3) / 4 + zeroSum S 1 (code.tail.count true) 0 code.tail := by
  obtain ⟨hS,hV,_⟩ := whole_code_telescoping_identity code hv
  have hl : code.tail.getLast? = some true := by
    cases code with
    | nil => exact absurd hv.1 (by simp)
    | cons b cs =>
      have hn : cs ≠ [] := by
        intro he
        subst cs
        exact absurd hv.1 (by simp)
      simpa only [List.tail_cons, List.getLast?_cons_of_ne_nil hn] using hv.2
  set S : ℚ := ((onePositionsFrom 1 code.tail).sum : ℚ)
  have hr : 0 < (code.tail.count true : ℚ) := by exact_mod_cast count_pos code.tail hl
  have hvol : 2 * S = ((2 * 0 + codeVolumeFrom 1 code.tail : ℕ) : ℚ) := by
    simpa [codeVolume] using hV.symm
  have ht := zero_loop S 1 0 code.tail hS (by omega) hl hvol
  rw [Nat.cast_one, Nat.cast_zero, initial_value S _ hr, add_comm 1] at ht
  dsimp only
  rw [graphK_thresholdGraph_eq_kemenyCode code hv, kemenyCode, hV]
  linear_combination ht

/-- Data recorded at a zero position. The position itself is h - r. -/
structure Gap where
  p : ℚ
  r : ℚ
  h : ℚ

/-- The gain at a later deletion includes this correction for each earlier zero. -/
def gapCorrection (S j : ℚ) (g : Gap) : ℚ :=
  zeroTerm (S-j) g.p (g.r-1) (g.h-1) - zeroTerm S g.p g.r g.h +
    j * (2 * (S - g.p + 2 * tri g.r) / (g.r * g.h * (g.h + 1)))

def correctionSlope (j : ℚ) (g : Gap) : ℚ :=
  2 * g.p * (1 / ((g.r-1) * (g.h-1) * g.h) - 1 / (g.r * g.h * (g.h+1))) +
    2 * j / (g.r * g.h * (g.h+1))

theorem correction_affine (S j d : ℚ) (g : Gap) :
    gapCorrection (S+d) j g - gapCorrection S j g = d * correctionSlope j g := by
  unfold gapCorrection correctionSlope zeroTerm
  rw [sub_add_cancel]
  ring

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

