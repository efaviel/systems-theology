import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

/-!
# An explicit first-gap test for connected threshold codes

For a code beginning with a zero, a nonempty one-run and a zero, let R count
ones and S be the sum of their zero-based positions. The first gap admits a
strictly improving insertion whenever S ≥ R(R+2), or S ≥ R(R+1) and R ≥ 8.
The exact comparison also retains a nonnegative correction from the suffix.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

set_option maxHeartbeats 2000000

/-- Contribution after subtracting the common affine suffix slope. -/
def headTerm (a m S : ℚ) : ℚ :=
  (a + m) * (m - a - 1) / 4 +
    a * (a + 1) * (S - (a + m) * (a + m + 1) / 2) / (m * (a + m + 1))

/-- Lower bound for the scaled insertion gain, centered at half-volume R(R+1). -/
def gapFloor (R m S : ℚ) : ℚ :=
  let z := S - R * (R + 1)
  R * (R ^ 2 - 3 * R - 4 * m - 6) / (4 * (R + 2)) +
    (R * (R + 1) * (R + 2) + 2 * m * (2 * R * (R + 1) - m - 1)) * z /
      (2 * m * (R + 1) * (R + 2)) +
    (R + m + 2) * z ^ 2 / (m * (R + 1) * (R + 2))

theorem suffix_const_nonpos (ps : List ℕ) : wholeCodeTeleConst ps ≤ 0 := by
  induction ps with
  | nil => simp [wholeCodeTeleConst]
  | cons p ps ih =>
    cases ps with
    | nil => simp [wholeCodeTeleConst]
    | cons q qs =>
      simp only [wholeCodeTeleConst]
      apply add_nonpos _ ih
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      positivity

private theorem head_identity (a m S : ℚ) (ha : 0 ≤ a) (hm : 0 < m) :
    let D := S - a * (a + 1) / 2 - m * (1 + a) - m * (m - 1) / 2
    (a + m) * (a + m - 1) / 4 +
        (2 * D * (S - D) * (1 / m - 1 / (a + m)) - a * S) / (1 + (a + m)) =
      headTerm a m S := by
  have hR : 0 < a + m := by positivity
  have hR1 : 0 < 1 + (a + m) := by positivity
  have hR2 : 0 < a + m + 1 := by positivity
  dsimp only [headTerm]
  field_simp
  ring

private theorem scaled_identity (a m S C K L : ℚ) (ha : 0 ≤ a) (hm : 0 < m)
    (hK : S * K = headTerm a m S + C)
    (hL : (S + a + 1) * L = headTerm (a + 1) m (S + a + 1) + C) :
    S * (S + a + 1) * (L - K) = (a + 1) * (gapFloor (a + m) m S - C) := by
  have h : S * (S + a + 1) * (L - K) =
      S * (headTerm (a + 1) m (S + a + 1) + C) - (S + a + 1) * (headTerm a m S + C) := by
    linear_combination S * hL - (S + a + 1) * hK
  rw [h]
  dsimp only [headTerm, gapFloor]
  rw [show a + 1 + m + 1 = a + m + 2 by ring]
  have h₁ : 0 < a + m + 1 := by positivity
  have h₂ : 0 < a + m + 2 := by positivity
  field_simp
  ring

theorem gapFloor_pos (R m S : ℚ) (hm : 0 < m) (ha : m + 1 ≤ R)
    (hR : 2 ≤ R) (h : (8 ≤ R ∧ R * (R + 1) ≤ S) ∨ R * (R + 2) ≤ S) :
    0 < gapFloor R m S := by
  have hr : 0 < R := by linarith
  have hb : 0 < 2 * R * (R + 1) - m - 1 := by nlinarith
  rcases h with ⟨h8, hS⟩ | hS
  · have hc : 0 < R ^ 2 - 3 * R - 4 * m - 6 := by nlinarith
    have hz : 0 ≤ S - R * (R + 1) := by linarith
    dsimp only [gapFloor]
    positivity
  · have heq : gapFloor R m (R * (R + 2)) =
        R * (R ^ 2 * m + 2 * R ^ 2 + 4 * m * (R - m) + (6 * R - 5 * m)) /
          (4 * m * (R + 1)) := by
      dsimp only [gapFloor]
      field_simp
      ring
    have hp : 0 < gapFloor R m (R * (R + 2)) := by
      have h₁ : 0 < R - m := by linarith
      have h₂ : 0 < 6 * R - 5 * m := by linarith
      rw [heq]
      positivity
    refine lt_of_lt_of_le hp ?_
    have hv : 0 ≤ R * (R + 2) - R * (R + 1) := by nlinarith
    have hz' := sub_le_sub_right hS (R * (R + 1))
    dsimp only [gapFloor]
    gcongr

theorem consecutive_sum (p a : ℕ) :
    ((List.range' p a).sum : ℚ) = (a : ℚ) * p + (a : ℚ) * (a - (1 : ℚ)) / 2 := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    rw [List.range'_succ, List.sum_cons, Nat.cast_add, ih]
    push_cast
    ring

theorem head_graph (code : List Bool) (a : ℕ) (ps : List ℕ) (S : ℚ)
    (hv : ValidThresholdCode code) (hm : 1 ≤ ps.length)
    (hp : onePositionsFrom 1 code.tail = List.range' 1 a ++ ps)
    (hS : ((onePositionsFrom 1 code.tail).sum : ℚ) = S) :
    S * (graphK (thresholdGraph code) - ((code.length - 1 : ℕ) : ℚ) + 1 / 2 -
          wholeCodeTeleSlope ps) =
      headTerm a ps.length S + wholeCodeTeleConst ps := by
  have hs : (ps.sum : ℚ) = S - (a : ℚ) * ((a : ℚ) + 1) / 2 := by
    rw [hp, List.sum_append, Nat.cast_add, consecutive_sum] at hS
    rw [Nat.cast_one] at hS
    linarith
  have ht := (whole_code_telescoping_identity code hv).2.2
  rw [hS, hp, List.length_append, List.length_range',
    wholeCodeTeleSum_range'_append S 1 a ps hm, wholeCodeTeleSum_affine, hs] at ht
  push_cast at ht
  have hm' : 0 < (ps.length : ℚ) := by exact_mod_cast hm
  have hh := head_identity a ps.length S (Nat.cast_nonneg _) hm'
  dsimp only at hh
  rw [graphK_thresholdGraph_eq_kemenyCode code hv]
  linear_combination ht + hh

/-- The designated gap is at zero-based position a+1. -/
def gapCode (a : ℕ) (tail : List Bool) : List Bool :=
  false :: (List.replicate a true ++ false :: tail)

private theorem rep_snoc (a : ℕ) :
    List.replicate (a + 1) true = List.replicate a true ++ [true] := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simpa only [List.replicate_succ, List.cons_append] using
      congrArg (fun xs : List Bool => true :: xs) ih

private theorem flip_gap (a : ℕ) (tail : List Bool) :
    flipBitAt (gapCode a tail) (a + 1) = false :: (List.replicate (a + 1) true ++ tail) := by
  have step (xs : List Bool) :
      flipBitAt (xs ++ false :: tail) xs.length = xs ++ true :: tail := by
    have hg : (xs ++ false :: tail)[xs.length]? = some false := by
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    have hd : (xs ++ false :: tail).drop (xs.length + 1) = tail := by
      rw [show xs ++ false :: tail = (xs ++ [false]) ++ tail by simp,
        show xs.length + 1 = (xs ++ [false]).length by simp, List.drop_left]
    unfold flipBitAt
    rw [List.take_left, hg, hd]
    simp
  rw [rep_snoc]
  simpa [gapCode] using step (false :: List.replicate a true)

theorem prefix_positions (p a : ℕ) (tail : List Bool) :
    onePositionsFrom p (List.replicate a true ++ tail) =
      List.range' p a ++ onePositionsFrom (p + a) tail := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, List.range'_succ]
    simp only [onePositionsFrom, ↓reduceIte, ih, List.cons_append]
    rw [show p + 1 + a = p + (a + 1) by omega]

theorem count_positions (p : ℕ) (tail : List Bool) :
    (onePositionsFrom p tail).length = tail.count true := by
  induction tail generalizing p with
  | nil => simp [onePositionsFrom]
  | cons b t ih => cases b <;> simp [onePositionsFrom, ih]

theorem valid_prefix (xs tail : List Bool) (hl : tail.getLast? = some true) :
    ValidThresholdCode (false :: (xs ++ tail)) := by
  have hne : tail ≠ [] := by rintro rfl; simp at hl
  have hp : 1 ≤ tail.length := List.length_pos_iff.mpr hne
  refine ⟨by simp; omega, ?_⟩
  rw [List.getLast?_cons_of_ne_nil (by simp [hne]), List.getLast?_append_of_ne_nil _ hne, hl]

/-- Exact gain at the first gap. The suffix contributes minus its nonpositive constant. -/
theorem first_gap_gain (a : ℕ) (tail : List Bool) (hl : tail.getLast? = some true) :
    let code := gapCode a tail
    let ps := onePositionsFrom (a + 2) tail
    let m : ℚ := tail.count true
    let S : ℚ := (onePositionsFrom 1 code.tail).sum
    S * (S + a + 1) * (graphK (thresholdGraph (flipBitAt code (a + 1))) -
          graphK (thresholdGraph code)) =
      ((a : ℚ) + 1) * (gapFloor (a + m) m S - wholeCodeTeleConst ps) := by
  dsimp only
  rw [flip_gap]
  set c := gapCode a tail
  set c' := false :: (List.replicate (a + 1) true ++ tail)
  set ps := onePositionsFrom (a + 2) tail
  set S : ℚ := ((onePositionsFrom 1 c.tail).sum : ℚ)
  have hp : onePositionsFrom 1 c.tail = List.range' 1 a ++ ps := by
    dsimp only [c, gapCode, List.tail_cons, ps]
    rw [prefix_positions]
    simp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte]
    rw [show 1 + a + 1 = a + 2 by omega]
  have hp' : onePositionsFrom 1 c'.tail = List.range' 1 (a + 1) ++ ps := by
    dsimp only [c', List.tail_cons, ps]
    rw [prefix_positions, show 1 + (a + 1) = a + 2 by omega]
  have hm : ps.length = tail.count true := count_positions _ _
  have hm1 : 1 ≤ ps.length := by
    rw [hm]
    exact List.count_pos_iff.mpr (List.mem_of_getLast? hl)
  have hv : ValidThresholdCode c := by
    simpa [c, gapCode] using valid_prefix (List.replicate a true ++ [false]) tail hl
  have hv' : ValidThresholdCode c' := valid_prefix _ _ hl
  have hS' : ((onePositionsFrom 1 c'.tail).sum : ℚ) = S + a + 1 := by
    dsimp only [S]
    rw [hp, hp', List.sum_append, List.sum_append, Nat.cast_add, Nat.cast_add,
      consecutive_sum, consecutive_sum]
    push_cast
    ring
  have hK := head_graph c a ps S hv hm1 hp rfl
  have hL := head_graph c' (a + 1) ps (S + a + 1) hv' hm1 hp' hS'
  have hlen : c'.length - 1 = c.length - 1 := by
    simp only [c', c, gapCode, List.length_cons, List.length_append, List.length_replicate]
    omega
  rw [hlen, Nat.cast_add, Nat.cast_one] at hL
  have hmpos : 0 < (ps.length : ℚ) := by exact_mod_cast hm1
  have h := scaled_identity a ps.length S _ _ _ (Nat.cast_nonneg _) hmpos hK hL
  rw [hm] at h
  linear_combination h

/-- Strict single-bit ascent under a bound depending only on half-volume and the number of ones. -/
theorem first_gap_improves (a : ℕ) (tail : List Bool) (ha : 1 ≤ a) (hl : tail.getLast? = some true)
    (h : let R : ℚ := (a : ℚ) + tail.count true
         let S : ℚ := (onePositionsFrom 1 (gapCode a tail).tail).sum
         (8 ≤ R ∧ R * (R + 1) ≤ S) ∨ R * (R + 2) ≤ S) :
    graphK (thresholdGraph (gapCode a tail)) <
      graphK (thresholdGraph (flipBitAt (gapCode a tail) (a + 1))) := by
  set c := gapCode a tail
  set S : ℚ := ((onePositionsFrom 1 c.tail).sum : ℚ)
  set m : ℚ := (tail.count true : ℚ)
  have hm : 1 ≤ m := by
    have hm' : 1 ≤ tail.count true := List.count_pos_iff.mpr (List.mem_of_getLast? hl)
    dsimp only [m]
    exact_mod_cast hm'
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hg := gapFloor_pos (a + m) m S (by linarith) (by linarith) (by linarith) h
  have ht := first_gap_gain a tail hl
  dsimp only at ht
  have hc := suffix_const_nonpos (onePositionsFrom (a + 2) tail)
  have hp : 0 < S * (S + a + 1) * (graphK (thresholdGraph (flipBitAt c (a + 1))) -
        graphK (thresholdGraph c)) := by
    rw [ht]
    exact mul_pos (by positivity) (by linarith)
  have hs : 0 ≤ S := by dsimp only [S]; positivity
  by_contra! hle
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle))) hp

private theorem positions_lower (p : ℕ) (xs : List Bool) (hl : xs.getLast? = some true) :
    let t : ℚ := xs.count true
    ((onePositionsFrom p xs).sum : ℚ) ≥ t * p + t * (t - 1) / 2 + xs.length - t := by
  induction xs generalizing p with
  | nil => simp at hl
  | cons b xs ih =>
    by_cases he : xs = []
    · subst xs
      cases b
      · simp at hl
      · simp [onePositionsFrom]
    rw [List.getLast?_cons_of_ne_nil he] at hl
    have ht : (1 : ℚ) ≤ xs.count true := by
      have hh : 1 ≤ xs.count true := List.count_pos_iff.mpr (List.mem_of_getLast? hl)
      exact_mod_cast hh
    have hi := ih (p + 1) hl
    dsimp only at hi ⊢
    simp at hi
    cases b <;> simp [onePositionsFrom] <;> linarith

/-- In particular, sufficiently large order alone certifies an improving insertion. -/
theorem first_gap_improves_of_order (a : ℕ) (tail : List Bool)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true)
    (h : let R : ℚ := (a : ℚ) + tail.count true
         let n : ℚ := (gapCode a tail).length
         (8 ≤ R ∧ R * (R + 3) / 2 + 1 ≤ n) ∨ R * (R + 5) / 2 + 1 ≤ n) :
    graphK (thresholdGraph (gapCode a tail)) <
      graphK (thresholdGraph (flipBitAt (gapCode a tail) (a + 1))) := by
  have hne : tail ≠ [] := by rintro rfl; simp at hl
  have hv : (gapCode a tail).tail.getLast? = some true := by
    dsimp only [gapCode, List.tail_cons]
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hne, hl]
  have hc : (gapCode a tail).tail.count true = a + tail.count true := by
    simp [gapCode]
  have hn : (gapCode a tail).length = (gapCode a tail).tail.length + 1 := rfl
  have hs := positions_lower 1 _ hv
  dsimp only at hs h
  rw [hc, Nat.cast_add, Nat.cast_one] at hs
  rw [hn, Nat.cast_add, Nat.cast_one] at h
  apply first_gap_improves a tail ha hl
  dsimp only
  rcases h with ⟨hr, ho⟩ | ho
  · exact Or.inl ⟨hr, by linarith⟩
  · exact Or.inr (by linarith)

/-! ## A two-flip certificate for wide first gaps

Scale the two gains by the new half-volumes and by the opposite bit
positions. The common suffix then cancels, leaving an expression affine in
the excess E of the suffix. Both coefficients are positive for b² ≥ 2R.
-/

def pairBase (a m b : ℚ) : ℚ :=
  let x := a - 1
  let y := m - 2
  let c₃ := 2 * (a + m) * (a + 2 * m + 2)
  let c₂ := 3 * a ^ 3 + 9 * a ^ 2 * m + 9 * a ^ 2 + 9 * a * m ^ 2 + 10 * a * m +
    6 * a + 3 * m ^ 3 + 5 * m ^ 2 + 2 * m
  let l := 3 * x ^ 3 + 3 * x ^ 2 * y + 20 * x ^ 2 + 5 * x * y ^ 2 + 18 * x * y +
    33 * x + 5 * y ^ 3 + 30 * y ^ 2 + 45 * y + 16
  let c := 4 * x ^ 4 + 14 * x ^ 3 * y + 54 * x ^ 3 + 22 * x ^ 2 * y ^ 2 + 138 * x ^ 2 * y +
    244 * x ^ 2 + 18 * x * y ^ 3 + 154 * x * y ^ 2 + 446 * x * y + 466 * x +
    6 * y ^ 4 + 70 * y ^ 3 + 290 * y ^ 2 + 514 * y + 344
  (c₃ * b + c₂) * (b ^ 2 - 2 * (a + m)) + l * b + c

def pairSlope (a m b : ℚ) : ℚ :=
  (a + m) * (m - 1) * (a + 2 * m + 2) * (b ^ 2 - 4) +
    a * (a ^ 3 + 3 * a ^ 2 * m + 3 * a ^ 2 + 3 * a * m ^ 2 + 6 * a * m + 2 * a +
      m ^ 3 + m ^ 2 + 4 * m) * (b - 2) +
    (3 * a ^ 4 + 8 * a ^ 3 * m + 10 * a ^ 3 + 5 * a ^ 2 * m ^ 2 + 23 * a ^ 2 * m +
      5 * a ^ 2 + 13 * a * m ^ 2 + a * (11 * m - 6) + 6 * m * (m ^ 2 - 1))

def suffixHead (j m E u : ℚ) : ℚ :=
  (2 * E * (u - E) / (m * (m - 1)) - u) / (j + m)

def pairChange (a m j E S : ℚ) : ℚ :=
  j * (headTerm (a + 1) m (S + a + 1) - headTerm a m S) +
    (a + 1) * (headTerm a (m - 1) (S - j) - headTerm a m S - suffixHead j m E (S - j))

set_option maxHeartbeats 6000000 in
theorem pair_identity (a m b E : ℚ) (ha : 1 ≤ a) (hm : 2 ≤ m) (hb : 1 ≤ b) :
    let S := (a + m) * (a + m + 1) / 2 + b * m + E
    pairChange a m (a + b + 1) E S =
      (a + 1) * (m * (m - 1) * pairBase a m b + 2 * E * pairSlope a m b) /
        (2 * (a + m) * (a + m + 1) * (a + m + 2) * (a + b + 1 + m) * m * (m - 1)) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hm' : 0 < m := by linarith
  have hm₁ : 0 < m - 1 := by linarith
  dsimp only [pairChange, suffixHead, headTerm]
  rw [show a + 1 + m + 1 = a + m + 2 by ring, show a + (m - 1) + 1 = a + m by ring]
  field_simp
  dsimp only [pairBase, pairSlope]
  ring

private theorem pair_positive (a m b E S : ℚ)
    (ha : 1 ≤ a) (hm : 2 ≤ m) (hb : 2 ≤ b) (he : 0 ≤ E)
    (hw : 2 * (a + m) ≤ b ^ 2) (hs : S = (a + m) * (a + m + 1) / 2 + b * m + E) :
    0 < pairChange a m (a + b + 1) E S := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hm' : 0 < m := by linarith
  have hm₁ : 0 < m - 1 := by linarith
  have hbase : 0 < pairBase a m b := by
    have hx := sub_nonneg.mpr ha
    have hy := sub_nonneg.mpr hm
    have hz := sub_nonneg.mpr hw
    dsimp only [pairBase]
    positivity
  have hslope : 0 < pairSlope a m b := by
    have hx := sub_nonneg.mpr hb
    have hy : 0 ≤ b ^ 2 - 4 := by nlinarith
    have hz : 0 < 11 * m - 6 := by linarith
    have hu : 0 < m ^ 2 - 1 := by nlinarith
    dsimp only [pairSlope]
    positivity
  rw [hs, pair_identity a m b E ha hm (by linarith)]
  positivity

private theorem pair_mix (a m j E S K L D T U C B : ℚ)
    (hK : S * (K - T) = headTerm a m S + C)
    (hL : (S + a + 1) * (L - T) = headTerm (a + 1) m (S + a + 1) + C)
    (hD : (S - j) * (D - U) = headTerm a (m - 1) (S - j) + B)
    (hT : T * (S - j) + C = suffixHead j m E (S - j) + (U * (S - j) + B)) :
    j * (S + a + 1) * (L - K) + (a + 1) * (S - j) * (D - K) = pairChange a m j E S := by
  unfold pairChange
  linear_combination j * hL + (a + 1) * hD - (j + a + 1) * hK - (a + 1) * hT


theorem gap_zeros (p z : ℕ) (xs : List Bool) :
    onePositionsFrom p (List.replicate z false ++ xs) = onePositionsFrom (p + z) xs := by
  induction z generalizing p with
  | zero => simp
  | succ z ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte, ih]
    rw [show p + 1 + z = p + (z + 1) by omega]

theorem flip_after_gap (a z : ℕ) (tail : List Bool) :
    flipBitAt (gapCode a (List.replicate z false ++ true :: tail)) (a + z + 2) =
      gapCode a (List.replicate z false ++ false :: tail) := by
  have step (xs : List Bool) :
      flipBitAt (xs ++ true :: tail) xs.length = xs ++ false :: tail := by
    have hg : (xs ++ true :: tail)[xs.length]? = some true := by
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    have hd : (xs ++ true :: tail).drop (xs.length + 1) = tail := by
      rw [show xs ++ true :: tail = (xs ++ [true]) ++ tail by simp,
        show xs.length + 1 = (xs ++ [true]).length by simp, List.drop_left]
    unfold flipBitAt
    rw [List.take_left, hg, hd]
    simp
  let xs := false :: (List.replicate a true ++ false :: List.replicate z false)
  have hx : xs.length = a + z + 2 := by
    simp only [xs, List.length_cons, List.length_append, List.length_replicate]
    omega
  rw [← hx]
  simpa [xs, gapCode] using step xs

theorem pair_suffix (j : ℕ) (ps : List ℕ) (hne : ps ≠ []) (u : ℚ) :
    let m : ℚ := (ps.length : ℚ) + 1
    let E := ((j :: ps).sum : ℚ) - m * j - m * (m - 1) / 2
    wholeCodeTeleSlope (j :: ps) * u + wholeCodeTeleConst (j :: ps) =
      suffixHead j m E u + (wholeCodeTeleSlope ps * u + wholeCodeTeleConst ps) := by
  dsimp only
  rw [← wholeCodeTeleSum_affine, ← wholeCodeTeleSum_affine]
  cases ps with
  | nil => contradiction
  | cons p rest =>
    simp only [wholeCodeTeleSum, suffixHead, Nat.cast_add, Nat.cast_one]

/-- Transfer a positive scalar comparison at the first gap to a legal
single-bit improvement. Here E is the nonnegative excess in the remaining
suffix and S is the half-volume of the original code. -/
theorem gap_pair_improves (a z : ℕ) (tail : List Bool) (hl : tail.getLast? = some true)
    (hgain : let m : ℚ := (tail.count true : ℚ) + 1
             let b : ℚ := (z : ℚ) + 1
             let S : ℚ := (onePositionsFrom 1
               (gapCode a (List.replicate z false ++ true :: tail)).tail).sum
             ∀ E : ℚ, 0 ≤ E → S = (a + m) * (a + m + 1) / 2 + b * m + E →
               0 < pairChange a m (a + b + 1) E S) :
    let c := gapCode a (List.replicate z false ++ true :: tail)
    graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c (a + 1))) ∨
    graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c (a + z + 2))) := by
  dsimp only
  rw [flip_after_gap, flip_gap]
  set c := gapCode a (List.replicate z false ++ true :: tail)
  set i := false :: (List.replicate (a + 1) true ++ (List.replicate z false ++ true :: tail))
  set d := gapCode a (List.replicate z false ++ false :: tail)
  set j := a + z + 2
  set ps := onePositionsFrom (j + 1) tail
  set m : ℚ := (ps.length : ℚ) + 1
  set b : ℚ := (z : ℚ) + 1
  set S : ℚ := ((onePositionsFrom 1 c.tail).sum : ℚ)
  set E : ℚ := ((j :: ps).sum : ℚ) - m * j - m * (m - 1) / 2
  have hpc : onePositionsFrom 1 c.tail = List.range' 1 a ++ (j :: ps) := by
    dsimp only [c, gapCode, List.tail_cons, ps]
    rw [prefix_positions]
    simp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte, gap_zeros]
    rw [show 1 + a + 1 + z = j by omega]
  have hpi : onePositionsFrom 1 i.tail = List.range' 1 (a + 1) ++ (j :: ps) := by
    dsimp only [i, List.tail_cons, ps]
    rw [prefix_positions, gap_zeros, show 1 + (a + 1) + z = j by omega]
    simp only [onePositionsFrom, ↓reduceIte]
  have hpd : onePositionsFrom 1 d.tail = List.range' 1 a ++ ps := by
    dsimp only [d, gapCode, List.tail_cons, ps]
    rw [prefix_positions]
    simp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte, gap_zeros]
    rw [show 1 + a + 1 + z = j by omega]
  have hvc : ValidThresholdCode c := by
    simpa [c, gapCode] using
      valid_prefix (List.replicate a true ++ [false] ++ List.replicate z false ++ [true]) tail hl
  have hvi : ValidThresholdCode i := by
    simpa [i] using
      valid_prefix (List.replicate (a + 1) true ++ List.replicate z false ++ [true]) tail hl
  have hvd : ValidThresholdCode d := by
    simpa [d, gapCode] using
      valid_prefix (List.replicate a true ++ [false] ++ List.replicate z false ++ [false]) tail hl
  have hj : (j : ℚ) = a + b + 1 := by dsimp only [j, b]; push_cast; ring
  have hmp : ps.length = tail.count true := count_positions _ _
  have hml : 1 ≤ ps.length := by
    rw [hmp]
    exact List.count_pos_iff.mpr (List.mem_of_getLast? hl)
  have he : 0 ≤ E := by
    have h := positions_lower (j + 1) tail hl
    dsimp only at h
    rw [← hmp, Nat.cast_add, Nat.cast_one] at h
    have hle : (ps.length : ℚ) ≤ tail.length := by
      rw [hmp]
      exact_mod_cast (List.count_le_length (a := true) (l := tail))
    dsimp only [E, m]
    rw [List.sum_cons, Nat.cast_add]
    linarith
  have hs : S = ((a : ℚ) + m) * ((a : ℚ) + m + 1) / 2 + b * m + E := by
    dsimp only [S, E]
    rw [hpc, List.sum_append, Nat.cast_add, consecutive_sum, Nat.cast_one, hj]
    ring
  have hiS : ((onePositionsFrom 1 i.tail).sum : ℚ) = S + a + 1 := by
    dsimp only [S]
    rw [hpi, hpc, List.sum_append, List.sum_append, Nat.cast_add, Nat.cast_add,
      consecutive_sum, consecutive_sum]
    push_cast
    ring
  have hdS : ((onePositionsFrom 1 d.tail).sum : ℚ) = S - j := by
    dsimp only [S]
    rw [hpd, hpc, List.sum_append, List.sum_append, List.sum_cons]
    push_cast
    ring
  have hlenI : i.length - 1 = c.length - 1 := by
    simp only [c, i, gapCode, List.length_cons, List.length_append, List.length_replicate]
    omega
  have hlenD : d.length - 1 = c.length - 1 := by
    simp only [c, d, gapCode, List.length_cons, List.length_append, List.length_replicate]
  have hK := head_graph c a (j :: ps) S hvc (by simp) hpc rfl
  have hL := head_graph i (a + 1) (j :: ps) (S + a + 1) hvi (by simp) hpi hiS
  have hD := head_graph d a ps (S - j) hvd hml hpd hdS
  have hmc : ((j :: ps).length : ℚ) = m := by
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, m]
  rw [hmc] at hK
  rw [hlenI, hmc, Nat.cast_add, Nat.cast_one] at hL
  rw [hlenD, show (ps.length : ℚ) = m - 1 by dsimp only [m]; ring] at hD
  have hT := pair_suffix j ps (by intro hh; simp [hh] at hml) (S - j)
  have hmix := pair_mix a m j E S _ _ _ _ _ _ _ hK hL hD hT
  dsimp only at hgain
  have hme : (tail.count true : ℚ) + 1 = m := by dsimp only [m]; rw [hmp]
  rw [hme] at hgain
  have hpos : 0 < pairChange a m (a + b + 1) E S := hgain E he hs
  rw [← hj, ← hmix] at hpos
  have hSp : 0 < S - j := by rw [← hdS]; exact (whole_code_telescoping_identity d hvd).1
  have hS : 0 < S := (whole_code_telescoping_identity c hvc).1
  by_contra! bad
  have h₁ := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (j : ℚ) * (S + a + 1) by positivity) (sub_nonpos.mpr bad.1)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ ((a : ℚ) + 1) * (S - j) by positivity) (sub_nonpos.mpr bad.2)
  linarith only [hpos, h₁, h₂]

/-- A gap of b = z+1 zeros between the first two one-runs cannot occur at
a single-bit local maximum if b² ≥ 2R. The tail still contains the final hub,
so both flip positions are strictly inside the code. -/
theorem wide_gap_improves (a z : ℕ) (tail : List Bool) (ha : 1 ≤ a)
    (hl : tail.getLast? = some true)
    (hw : 2 * (a + (tail.count true + 1)) ≤ (z + 1) ^ 2) :
    let c := gapCode a (List.replicate z false ++ true :: tail)
    graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c (a + 1))) ∨
    graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c (a + z + 2))) := by
  apply gap_pair_improves a z tail hl
  dsimp only
  intro E he hs
  let m : ℚ := (tail.count true : ℚ) + 1
  let b : ℚ := (z : ℚ) + 1
  have hm : 2 ≤ m := by
    have hml : 1 ≤ tail.count true := List.count_pos_iff.mpr (List.mem_of_getLast? hl)
    have hh : (1 : ℚ) ≤ tail.count true := by exact_mod_cast hml
    dsimp only [m]
    linarith
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hw' : 2 * ((a : ℚ) + m) ≤ b ^ 2 := by
    dsimp only [m, b]
    exact_mod_cast hw
  have hb : 2 ≤ b := by
    have h₀ : 0 < b := by dsimp only [b]; positivity
    nlinarith
  exact pair_positive a m b E _ ha' hm hb he hw' hs

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

