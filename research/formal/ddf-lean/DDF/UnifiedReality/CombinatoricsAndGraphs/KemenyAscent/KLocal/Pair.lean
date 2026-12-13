import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Blocks
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Median

/-!
# A two-candidate comparison in graphK

One flip inserts at the first zero after the leading run, and the other
deletes any specified later nonterminal one. The weighted sum of the two
gains depends on the suffix only through its count and its position sum.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def initialCost (S x A q : ℚ) : ℚ :=
  zeroTerm S A q (x+q) + x * (2 * (S - A + 2*tri q) / (q*(x+q)*(x+q+1)))

private theorem cost_eq (S a q : ℚ) (ha : 0 ≤ a) (hq : 0 < q) :
    (a+q+2)/2 + initialCost S (a+1) (tri a) q =
      (a+1) * firstThreshold (a+q) q S := by
  unfold initialCost zeroTerm firstThreshold tri
  rw [show a+1+q = a+q+1 by ring, show a+q+1+1 = a+q+2 by ring]
  field_simp
  ring

private theorem initial_mix (S j x A q : ℚ) :
    mix x j 0 (zeroTerm S A q (x+q)) (zeroTerm (S-j) A (q-1) (x+q-1)) =
      x * gapCorrection S j ⟨A,q,x+q⟩ - j * initialCost S x A q := by
  dsimp only [mix, gapCorrection, initialCost]
  ring

def before (x A r : ℕ) (xs : List Bool) : List Gap :=
  traceGaps x (xs.count true + r + 1) A (false :: xs)

/-- Identity for the entire list of zeros. Here x is the inserted position,
j the deleted position, r the number of ones strictly following j and A the
sum of the ones before x. -/
theorem zero_pair (S : ℚ) (x j A r : ℕ) (xs ys : List Bool)
    (hj : j = x + 1 + xs.length) :
    let q := xs.count true + r + 1
    let P := A + prefixSumFrom (x+1) xs
    mix x j
      (zeroSum (S+x) x (q+1) A (true :: (xs ++ true :: ys)))
      (zeroSum S x q A (false :: (xs ++ true :: ys)))
      (zeroSum (S-j) x (xs.count true+r) A (false :: (xs ++ false :: ys))) =
      x * ((before x A r xs).map (gapCorrection S j)).sum +
        x * zeroTerm (S-j) P r ((j : ℚ)+r) - j * initialCost S x A q := by
  dsimp only [before]
  simp only [zeroSum, traceGaps, List.map_cons, List.sum_cons, Nat.add_sub_cancel]
  have hc : xs.count true + r + 1 = xs.count true + (r+1) := by omega
  rw [hc, zeroSum_append, zeroSum_append, zeroSum_append, ← hj]
  simp only [zeroSum, Nat.add_sub_cancel]
  rw [show A+x+prefixSumFrom (x+1) xs + j =
    A+prefixSumFrom (x+1) xs + j + x by omega]
  have hbl := block_mixed S j x (x+1) (xs.count true + r) A xs (by omega)
  have hsu := suffix_mixed S x j (j+1) r (A+prefixSumFrom (x+1) xs) ys
  have hin := initial_mix S j x A (xs.count true + (r+1) : ℕ)
  rw [hc] at hbl
  push_cast at hin
  rw [show ((xs.count true : ℚ) + (r+1) - 1) = xs.count true + r by ring,
    show ((x : ℚ) + (xs.count true + (r+1)) - 1) = x + (xs.count true + r) by ring] at hin
  push_cast at hbl hsu ⊢
  unfold mix at *
  linear_combination hbl + hsu + hin

theorem prefix_append (i : ℕ) (xs ys : List Bool) :
    prefixSumFrom i (xs ++ ys) =
      prefixSumFrom i xs + prefixSumFrom (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [prefixSumFrom]
  | cons b xs ih =>
    simp only [List.cons_append, prefixSumFrom, ih, List.length_cons]
    rw [show i+(xs.length+1) = i+1+xs.length by omega, ← add_assoc (if b = true then i else 0)]

theorem prefix_eq_positions (i : ℕ) (xs : List Bool) :
    (onePositionsFrom i xs).sum = prefixSumFrom i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [prefixSumFrom, onePositionsFrom, ih]

theorem prefix_replicate (i a : ℕ) :
    (prefixSumFrom i (List.replicate a true) : ℚ) =
      a * (i : ℚ) + a * ((a : ℚ) - 1) / 2 := by
  induction a generalizing i with
  | zero => simp [prefixSumFrom]
  | succ a ih =>
    rw [List.replicate_succ, prefixSumFrom, ite_eq_left rfl, Nat.cast_add, ih]
    push_cast
    ring

def code (a : ℕ) (tail : List Bool) : List Bool :=
  false :: (List.replicate a true ++ tail)

noncomputable def adjusted (a : ℕ) (tail : List Bool) : ℚ :=
  let N : ℚ := (code a tail).tail.length
  graphK (thresholdGraph (code a tail)) - N + 1/2 - 2/(N+1)

theorem head_score (a : ℕ) (tail : List Bool) (S : ℚ) (h : tail.getLast? = some true)
    (hS : S = (prefixSumFrom 1 (List.replicate a true) : ℚ) + prefixSumFrom (a+1) tail) :
    S * adjusted a tail =
      -((a : ℚ) + tail.count true) * (a + (tail.count true : ℚ) + 3) / 4 +
        zeroSum S (a+1) (tail.count true) (prefixSumFrom 1 (List.replicate a true)) tail := by
  have hn : tail ≠ [] := by rintro rfl; simp at h
  have hv : ValidThresholdCode (code a tail) := by
    refine ⟨?_,?_⟩
    · have hp := List.length_pos_iff.mpr hn
      simp only [code, List.length_cons, List.length_append, List.length_replicate]
      omega
    · dsimp only [code]
      rw [List.getLast?_cons_of_ne_nil (by simp [hn]), List.getLast?_append_of_ne_nil _ hn, h]
  have ht := graphK_zero_positions (code a tail) hv
  have he : ((onePositionsFrom 1 (code a tail).tail).sum : ℚ) = S := by
    rw [prefix_eq_positions]
    dsimp only [code, List.tail_cons]
    rw [prefix_append, List.length_replicate, Nat.cast_add, Nat.add_comm 1, hS]
  have hc : (code a tail).tail.count true = a + tail.count true := by simp [code]
  dsimp only at ht
  rw [he, hc, Nat.cast_add] at ht
  unfold adjusted
  rw [ht]
  dsimp only [code, List.tail_cons]
  rw [zeroSum_initial]



private theorem combine (S a q K j P U V W A B C : ℚ) (gs : List Gap)
    (ha : 0 ≤ a) (hq : 0 < q) (hj : 0 < j)
    (hp : (S+(a+1))*U = -(a+(q+1))*(a+(q+1)+3)/4 + A)
    (hb : S*V = -(a+q)*(a+q+3)/4 + B)
    (hm : (S-j)*W = -(a+(q-1))*(a+(q-1)+3)/4 + C)
    (hz : mix (a+1) j A B C =
      (a+1) * (gs.map (gapCorrection S j)).sum +
        (a+1) * zeroTerm (S-j) P (K-1) (j+K-1) -
          j * initialCost S (a+1) (tri a) q) :
    j*(S+(a+1))*(U-V) + (a+1)*(S-j)*(W-V) =
      (a+1)*j*pairTest (a+q) q K j P S gs := by
  have hc := cost_eq S a q ha hq
  unfold mix at hz
  unfold pairTest deleteThreshold
  rw [mul_sub ((a+1)*j), mul_assoc (a+1) j, mul_div_cancel₀ _ hj.ne']
  linear_combination j*hp - (j+(a+1))*hb + (a+1)*hm + hz - j*hc

/-- The two candidate bits bracket an arbitrary middle block. -/
def segment (b c : Bool) (xs ys : List Bool) : List Bool :=
  b :: (xs ++ c :: ys)

private theorem segment_last (b c : Bool) (xs ys : List Bool) (hy : ys.getLast? = some true) :
    (segment b c xs ys).getLast? = some true := by
  have hne : ys ≠ [] := by rintro rfl; simp at hy
  unfold segment
  rw [List.getLast?_cons_of_ne_nil (by simp),
    List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hne, hy]

theorem segment_volume (b c : Bool) (x : ℕ) (xs ys : List Bool) :
    let j := x+1+xs.length
    prefixSumFrom x (segment b c xs ys) =
      (if b then x else 0) + (prefixSumFrom (x+1) xs +
        ((if c then j else 0) + prefixSumFrom (j+1) ys)) := by
  simp only [segment, prefixSumFrom, prefix_append]

/-- Weighted comparison for two explicit alternatives, expressed in the
adjusted graph constant whose length term cancels on both sides. -/
theorem segment_pair (a : ℕ) (xs ys : List Bool) (hy : ys.getLast? = some true) :
    let x := a+1
    let j := x+1+xs.length
    let A := prefixSumFrom 1 (List.replicate a true)
    let P := A + prefixSumFrom (x+1) xs
    let S : ℚ := (P : ℚ) + j + prefixSumFrom (j+1) ys
    let r := ys.count true
    let q := xs.count true+r+1
    let R : ℚ := (a : ℚ)+q
    let base := adjusted a (segment false true xs ys)
    j*(S+x)*(adjusted a (segment true true xs ys)-base) +
      x*(S-j)*(adjusted a (segment false false xs ys)-base) =
        (x : ℚ)*j*pairTest R q ((r : ℚ)+1) j P S (before x A r xs) := by
  dsimp only
  set x := a+1
  set j := x+1+xs.length
  set A := prefixSumFrom 1 (List.replicate a true)
  set P := A + prefixSumFrom (x+1) xs
  set S : ℚ := (P : ℚ) + j + prefixSumFrom (j+1) ys
  set r := ys.count true
  set q := xs.count true+r+1
  have hx : (x : ℚ) = a+1 := by simp [x]
  have hj : 0 < (j : ℚ) := by dsimp only [j]; positivity
  have hq : 0 < (q : ℚ) := by dsimp only [q]; positivity
  have ht : (A : ℚ) = tri a := by
    dsimp only [A]
    rw [prefix_replicate, Nat.cast_one, tri]
    ring
  have h0 : (segment false true xs ys).count true = q := by simp [segment, q, r, add_assoc]
  have hp : (segment true true xs ys).count true = q+1 := by simp [segment, q, r, add_assoc]
  have hm : (segment false false xs ys).count true = xs.count true+r := by simp [segment, r]
  have hB := head_score a (segment false true xs ys) S (segment_last _ _ _ _ hy) (by
    rw [segment_volume]
    dsimp only [S, P, A, j, x]
    simp
    ring)
  have hA := head_score a (segment true true xs ys) (S+x) (segment_last _ _ _ _ hy) (by
    rw [segment_volume]
    dsimp only [S, P, A, j, x]
    simp
    ring)
  have hC := head_score a (segment false false xs ys) (S-j) (segment_last _ _ _ _ hy) (by
    rw [segment_volume]
    dsimp only [S, P, A, j, x]
    simp
    ring)
  rw [h0] at hB
  rw [hp, Nat.cast_add q 1, Nat.cast_one] at hA
  rw [hm, show ((xs.count true+r : ℕ) : ℚ) = (q : ℚ)-1 by simp [q]] at hC
  have hz := zero_pair S x j A r xs ys rfl
  dsimp only at hz
  rw [ht] at hz
  have hcs := combine S a q ((r : ℚ)+1) j P _ _ _ _ _ _ (before x A r xs)
    (Nat.cast_nonneg _) hq hj
    (by rw [← hx]; exact hA) hB hC (by
      rw [← hx, add_sub_cancel_right, show (j : ℚ) + (r+1) - 1 = j + r by ring]
      exact hz)
  rw [← hx] at hcs
  exact hcs



theorem flip_split (pre suf : List Bool) (b : Bool) :
    flipBitAt (pre ++ b :: suf) pre.length = pre ++ (!b) :: suf := by
  unfold flipBitAt
  rw [List.take_left, List.getElem?_append_right le_rfl, Nat.sub_self]
  have hd : (pre ++ b :: suf).drop (pre.length+1) = suf := by
    rw [show pre ++ b :: suf = (pre ++ [b]) ++ suf by simp,
      ← show (pre ++ [b]).length = pre.length+1 by simp, List.drop_left]
  rw [hd]
  simp

theorem flip_first (a : ℕ) (xs ys : List Bool) :
    flipBitAt (code a (segment false true xs ys)) (a+1) =
      code a (segment true true xs ys) := by
  simpa [code, segment] using flip_split (false :: List.replicate a true)
    (xs ++ true :: ys) false

theorem flip_later (a : ℕ) (xs ys : List Bool) :
    flipBitAt (code a (segment false true xs ys)) (a+1+1+xs.length) =
      code a (segment false false xs ys) := by
  have h := flip_split (false :: (List.replicate a true ++ false :: xs)) ys true
  have hl : (false :: (List.replicate a true ++ false :: xs)).length = a+1+1+xs.length := by
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega
  rw [hl] at h
  simpa [code, segment] using h

private theorem adjusted_sub (a : ℕ) (xs ys : List Bool) (b c : Bool) :
    adjusted a (segment b c xs ys) - adjusted a (segment false true xs ys) =
      graphK (thresholdGraph (code a (segment b c xs ys))) -
        graphK (thresholdGraph (code a (segment false true xs ys))) := by
  simp only [adjusted, code, segment, List.tail_cons, List.length_append, List.length_cons]
  ring

/-- Pair positivity is sufficient to exhibit a strictly improving single-bit flip. -/
theorem pair_ascent (a : ℕ) (xs ys : List Bool) (hy : ys.getLast? = some true)
    (ht :
      let x := a+1
      let j := x+1+xs.length
      let A := prefixSumFrom 1 (List.replicate a true)
      let P := A + prefixSumFrom (x+1) xs
      let S : ℚ := (P : ℚ) + j + prefixSumFrom (j+1) ys
      let r := ys.count true
      let q := xs.count true+r+1
      0 < pairTest ((a : ℚ)+q) q ((r : ℚ)+1) j P S (before x A r xs)) :
    let c := code a (segment false true xs ys)
    graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c (a+1))) ∨
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c (a+1+1+xs.length))) := by
  have he := segment_pair a xs ys hy
  dsimp only at ht he ⊢
  rw [adjusted_sub, adjusted_sub] at he
  rw [flip_first, flip_later]
  have hpos := mul_pos (show (0 : ℚ) < (a+1 : ℕ) * ((a+1+1+xs.length : ℕ) : ℚ) by
    positivity) ht
  rw [← he] at hpos
  rw [show ((prefixSumFrom 1 (List.replicate a true) + prefixSumFrom (a+1+1) xs : ℕ) : ℚ) +
    (a+1+1+xs.length : ℕ) + prefixSumFrom (a+1+1+xs.length+1) ys -
    (a+1+1+xs.length : ℕ) = ((prefixSumFrom 1 (List.replicate a true) +
      prefixSumFrom (a+1+1) xs : ℕ) : ℚ) + prefixSumFrom (a+1+1+xs.length+1) ys by ring] at hpos
  by_contra! h
  exact (not_lt_of_ge (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h.1))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h.2)))) hpos

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

