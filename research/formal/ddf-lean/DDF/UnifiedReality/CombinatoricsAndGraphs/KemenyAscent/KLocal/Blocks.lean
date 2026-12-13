import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.ZeroPositions

/-!
# Cancellation in a pair of single-bit gains

This file records the zero positions strictly before a chosen deletion.
It proves cancellation of the common suffix, for any intervening bit string.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def traceGaps (i r P : ℕ) : List Bool → List Gap
  | [] => []
  | false :: xs => ⟨P, r, (i : ℚ) + r⟩ :: traceGaps (i+1) r P xs
  | true :: xs => traceGaps (i+1) (r-1) (P+i) xs

def mix (x j a b c : ℚ) : ℚ := j * (a-b) + x * (c-b)

theorem mix_add (x j a b c u v w : ℚ) :
    mix x j (a+u) (b+v) (c+w) = mix x j a b c + mix x j u v w := by
  unfold mix
  ring

theorem zeroSum_append (S : ℚ) (i r P : ℕ) (xs ys : List Bool) :
    zeroSum S i (xs.count true + r) P (xs ++ ys) =
      zeroSum S i (xs.count true + r) P xs +
        zeroSum S (i+xs.length) r (P + prefixSumFrom i xs) ys := by
  induction xs generalizing i P with
  | nil => simp [prefixSumFrom, zeroSum]
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [List.count_cons, Bool.false_beq, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero, List.cons_append, zeroSum, List.length_cons,
        prefixSumFrom, zero_add]
      rw [ih, show i + (xs.length+1) = i+1+xs.length by omega, ← add_assoc (zeroTerm _ _ _ _)]
    | true =>
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.cons_append,
        zeroSum, List.length_cons, prefixSumFrom]
      rw [show xs.count true + 1 + r - 1 = xs.count true + r by omega,
        ih, show i + (xs.length+1) = i+1+xs.length by omega, add_assoc P i]

/-- The contribution of the preceding run of ones vanishes in zero coordinates. -/
theorem zeroSum_true (S : ℚ) (i r P a : ℕ) :
    zeroSum S i r P (List.replicate a true) = 0 := by
  induction a generalizing i r P with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ, zeroSum, ih]

theorem zeroSum_initial (S : ℚ) (a : ℕ) (xs : List Bool) :
    zeroSum S 1 (a + xs.count true) 0 (List.replicate a true ++ xs) =
      zeroSum S (a+1) (xs.count true) (prefixSumFrom 1 (List.replicate a true)) xs := by
  have hz := zeroSum_append S 1 (xs.count true) 0 (List.replicate a true) xs
  rw [zeroSum_true, zero_add, zero_add, List.length_replicate, Nat.add_comm 1] at hz
  simpa using hz

private theorem block_step (S x j p r h : ℚ) :
    mix x j (zeroTerm (S+x) (p+x) r h) (zeroTerm S p r h)
      (zeroTerm (S-j) p (r-1) (h-1)) = x * gapCorrection S j ⟨p,r,h⟩ := by
  dsimp only [mix, gapCorrection, zeroTerm]
  ring

theorem block_mixed (S j : ℚ) (x i r P : ℕ) (xs : List Bool)
    (hr : xs.count true ≤ r) :
    mix x j (zeroSum (S+x) i (r+1) (P+x) xs)
      (zeroSum S i (r+1) P xs) (zeroSum (S-j) i r P xs) =
        x * ((traceGaps i (r+1) P xs).map (gapCorrection S j)).sum := by
  induction xs generalizing i r P with
  | nil => simp [zeroSum, mix, traceGaps]
  | cons b xs ih =>
    cases b with
    | false =>
      simp at hr
      simp only [zeroSum, traceGaps, List.map_cons, List.sum_cons]
      rw [mix_add, ih (i+1) r P hr, mul_add]
      have h := block_step S x j P (r+1 : ℕ) ((i : ℚ) + (r+1 : ℕ))
      push_cast at h ⊢
      rw [show (i : ℚ) + (r + 1) - 1 = i + r by ring, add_sub_cancel_right] at h
      rw [h]
    | true =>
      simp at hr
      simp only [zeroSum, traceGaps, Nat.add_sub_cancel]
      have hi := ih (i+1) (r-1) (P+i) (by omega)
      rw [show r-1+1 = r by omega, show P+i+x = P+x+i by omega] at hi
      exact hi

private theorem suffix_step (S x j P r h : ℚ) :
    mix x j (zeroTerm (S+x) (P+j+x) r h) (zeroTerm S (P+j) r h)
      (zeroTerm (S-j) P r h) = 0 := by
  unfold mix zeroTerm
  ring

theorem suffix_mixed (S : ℚ) (x j i r P : ℕ) (xs : List Bool) :
    mix x j (zeroSum (S+x) i r (P+j+x) xs) (zeroSum S i r (P+j) xs)
      (zeroSum (S-j) i r P xs) = 0 := by
  induction xs generalizing i r P with
  | nil => simp [zeroSum, mix]
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [zeroSum]
      rw [mix_add, ih, add_zero]
      push_cast
      apply suffix_step
    | true =>
      simp only [zeroSum]
      rw [show P+j+x+i = P+i+j+x by omega, show P+j+i = P+i+j by omega, ih]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

