import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Pair
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

/-!
# A terminal run of length at least two guarantees a strict improvement

For any threshold creation code whose tail ends in two ones, flipping some
nonterminal one to zero strictly raises graphK. The head is arbitrary. Index
one is eligible, so the improving code may lose an initial 01 prefix. Its
length and terminal one are preserved.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

set_option maxHeartbeats 3000000

theorem volume_mass (j : ℕ) (xs : List Bool) :
    (codeVolumeFrom j xs : ℚ) = 2 * mass j xs := by
  induction xs generalizing j with
  | nil => simp [codeVolumeFrom, mass]
  | cons b xs ih =>
    cases b <;> simp only [codeVolumeFrom, mass, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_add, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, ih, Nat.cast_one] <;> ring

theorem scan_loop (S : ℚ) (j P : ℕ) (xs : List Bool) (hS : 0 < S) (hj : 0 < j) :
    scan S j P xs = S * kemenyLoop (2 * S) j (xs.count true) P xs := by
  induction xs generalizing j P with
  | nil => simp [scan, kemenyLoop]
  | cons b xs ih =>
    cases b with
    | false =>
      have hs :
          scaled S P 0 (tri j) (rank xs) =
            S * kemenyStep (2 * S) j (xs.count true) P false := by
        by_cases hr : xs.count true = 0
        · simp [rank, hr, scaled, kemenyStep]
        · simpa [rank] using
            (step_scaled S j (xs.count true) P false hS hj (Nat.pos_of_ne_zero hr)).symm
      have hc : (false :: xs).count true = xs.count true := by simp
      have ht := ih (j + 1) P (by omega)
      push_cast at ht
      rw [scan, kemenyLoop, hc, ite_eq_right (by decide), mul_add, hs, ht]
    | true =>
      have hs :
          scaled S (P - (j : ℚ) * (j - 1 : ℚ) / 2) 1 (tri j) (j + (rank xs + 1)) =
            S * kemenyStep (2 * S) j (xs.count true + 1) P true := by
        simpa [rank, add_comm] using
          (step_scaled S j (xs.count true + 1) P true hS hj (by omega)).symm
      have ht := ih (j + 1) (P + j) (by omega)
      push_cast at ht
      rw [scan, kemenyLoop, List.count_cons_self, ite_eq_left rfl,
        Nat.add_sub_cancel, mul_add, hs, ht]

theorem mass_delete (j : ℚ) (u v : List Bool) :
    mass j (u ++ false :: v) = mass j (u ++ true :: v) - (j + u.length) := by
  induction u generalizing j with
  | nil => simp [mass]
  | cons b u ih =>
    cases b <;> simp only [List.cons_append, mass, List.length_cons, Nat.cast_add, Nat.cast_one]
      <;> rw [ih (j + 1)] <;> ring

theorem mass_pos (cs : List Bool) (hlast : cs.getLast? = some true) : 0 < mass 1 cs := by
  have hr : 1 ≤ rank cs := by
    induction cs with
    | nil => simp at hlast
    | cons b xs ih =>
      cases b with
      | false =>
        have hn : xs ≠ [] := by intro he; simp [he] at hlast
        rw [List.getLast?_cons_of_ne_nil hn] at hlast
        rw [rank_false]
        exact ih hlast
      | true =>
        rw [rank_true]
        linarith [rank_nonneg xs]
  nlinarith only [hr, mass_min 1 cs]

theorem scan_value (b : Bool) (cs : List Bool) (h : 0 < mass 1 cs) :
    scan (mass 1 cs) 1 0 cs = mass 1 cs * (kemenyCode (b :: cs) - cs.length) := by
  have hs := scan_loop (mass 1 cs) 1 0 cs h (by decide)
  simpa [kemenyCode, codeVolume, volume_mass] using hs

private theorem flip_split (u v : List Bool) :
    flipBitAt (u ++ true :: v) u.length = u ++ false :: v := by
  have hg : (u ++ true :: v)[u.length]? = some true := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have hd : (u ++ true :: v).drop (u.length + 1) = v := by
    have hl : (u ++ [true]).length = u.length + 1 := by simp
    rw [show u ++ true :: v = (u ++ [true]) ++ v by simp, ← hl, List.drop_left]
  rw [flipBitAt, List.take_left, hg, hd]
  simp

theorem terminal11_single_bit_ascent (b : Bool) (xs : List Bool) :
    let code := b :: (xs ++ [true, true])
    ValidThresholdCode code ∧
    ∃ j : ℕ, 1 ≤ j ∧ j + 1 < code.length ∧ code[j]? = some true ∧
      (flipBitAt code j).length = code.length ∧ ValidThresholdCode (flipBitAt code j) ∧
      graphK (thresholdGraph code) < graphK (thresholdGraph (flipBitAt code j)) := by
  intro code
  let cs := xs ++ [true, true]
  have hl : cs.getLast? = some true := by simp [cs]
  have hv : ValidThresholdCode code := by
    change ValidThresholdCode (b :: (xs ++ [true, true]))
    exact ⟨by simp, by rw [List.getLast?_cons_of_ne_nil (by simp)]; exact hl⟩
  refine ⟨hv, ?_⟩
  obtain ⟨u, v, hn, he, hg⟩ := exists_scan_deletion xs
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
    exact flip_split (b :: u) v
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

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

