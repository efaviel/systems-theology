import KProof.Certificates

/-!
# Six-run single-bit ascent

For arbitrary positive a, b, c, d, one of two explicit interior flips
strictly increases Kemeny's constant on `0 1^a 0^b 1^c 0^d 1`.
The graph identity also covers the boundary cases where a run vanishes.
-/

namespace ThreeProblems.KProof

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def sixCode (a b c d : ℕ) : List Bool :=
  false :: (List.replicate a true ++ (List.replicate b false ++
    (List.replicate c true ++ (List.replicate d false ++ [true]))))

private theorem valid (a b c d : ℕ) : ValidThresholdCode (sixCode a b c d) := by
  unfold ValidThresholdCode sixCode
  constructor
  · simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  · rw [List.getLast?_cons_of_ne_nil (by simp)]
    simp only [← List.append_assoc]
    rw [List.getLast?_append_of_ne_nil _ (by decide : [true] ≠ [])]
    rfl

private theorem code_length (a b c d : ℕ) :
    (sixCode a b c d).length - 1 = a + b + c + d + 1 := by
  simp only [sixCode, List.length_cons, List.length_append, List.length_replicate, List.length_nil]
  omega

private theorem pos_zero (p m : ℕ) (s : List Bool) :
    onePositionsFrom p (List.replicate m false ++ s) = onePositionsFrom (p + m) s := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, onePositionsFrom, ite_eq_right (by decide), ih,
      show p + 1 + m = p + (m + 1) by omega]

private theorem pos_one (p m : ℕ) (s : List Bool) :
    onePositionsFrom p (List.replicate m true ++ s) =
      List.range' p m ++ onePositionsFrom (p + m) s := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, onePositionsFrom, ite_eq_left rfl, ih,
      List.range'_succ, List.cons_append, show p + 1 + m = p + (m + 1) by omega]

private def indices (a b c d : ℕ) : List ℕ :=
  List.range' 1 a ++ (List.range' (1 + a + b) c ++ [1 + a + b + c + d])

private theorem positions (a b c d : ℕ) :
    onePositionsFrom 1 (sixCode a b c d).tail = indices a b c d := by
  unfold sixCode indices
  rw [List.tail_cons, pos_one, pos_zero, pos_one, pos_zero]
  rfl

private theorem range_sum (p m : ℕ) :
    ((List.range' p m).sum : ℚ) = (m : ℚ) * p + (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.sum_cons, Nat.cast_add, ih]
    push_cast
    ring

private theorem indices_sum (a b c d : ℕ) :
    ((indices a b c d).sum : ℚ) = volume a b c d := by
  simp only [indices, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
    Nat.cast_add, Nat.cast_one, range_sum, volume]
  ring

private theorem indices_length (a b c d : ℕ) :
    (indices a b c d).length = a + c + 1 := by
  simp [indices, Nat.add_assoc]

private theorem score_expansion (a b c d : ℕ) :
    let r : ℚ := (a : ℚ) + (c : ℚ) + 1
    let v := volume a b c d
    r * (r - 1) / 4 + wholeCodeTeleSum v (indices a b c d) =
      scaledScore a b c d := by
  dsimp only
  unfold indices
  rw [wholeCodeTeleSum_range'_append _ _ _ _ (by simp),
    wholeCodeTeleSum_range'_append _ _ _ _ (by simp)]
  simp only [List.length_append, List.length_range', List.length_cons, List.length_nil,
    List.sum_append, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add, Nat.cast_one,
    range_sum, wholeCodeTeleSum, scaledScore, volume]
  field_simp
  ring

/-- Graph-level evaluation. All four parameters may be zero. -/
theorem graphK_sixCode (a b c d : ℕ) :
    graphK (thresholdGraph (sixCode a b c d)) =
      ((a : ℚ) + b + c + d + 1 - 1 / 2) + scaledScore a b c d / volume a b c d := by
  have h := valid a b c d
  rw [graphK_thresholdGraph_eq_kemenyCode _ h]
  have ht := (whole_code_telescoping_identity _ h).2.2
  rw [positions, indices_sum, indices_length, code_length] at ht
  push_cast at ht
  have he := score_expansion a b c d
  dsimp only at he
  have hv : 0 < volume a b c d := by unfold volume; positivity
  rw [← sub_eq_iff_eq_add', eq_div_iff hv.ne']
  linarith only [ht, he]

private theorem flip_split (l t : List Bool) (b : Bool) :
    flipBitAt (l ++ b :: t) l.length = l ++ (!b) :: t := by
  unfold flipBitAt
  have ht : (l ++ b :: t).take l.length = l := List.take_left
  have hg : (l ++ b :: t)[l.length]? = some b := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have hd : (l ++ b :: t).drop (l.length + 1) = t := by
    have hl : (l ++ [b]).length = l.length + 1 := by simp
    rw [show l ++ b :: t = (l ++ [b]) ++ t by simp, ← hl, List.drop_left]
  rw [ht, hg, hd]
  simp

private theorem replicate_end (n : ℕ) (v : Bool) :
    List.replicate (n + 1) v = List.replicate n v ++ [v] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.replicate_succ, ih]
    rw [← List.cons_append, ← List.replicate_succ]

theorem add_bit (a b c d : ℕ) :
    flipBitAt (sixCode a (b + 1) c d) (a + 1) = sixCode (a + 1) b c d := by
  have h := flip_split (false :: List.replicate a true) (List.replicate b false ++
    (List.replicate c true ++ (List.replicate d false ++ [true]))) false
  unfold sixCode
  rw [List.replicate_succ (n := b), replicate_end a true]
  simpa only [List.length_cons, List.length_replicate, List.cons_append, List.append_assoc,
    List.nil_append, Bool.not_false] using h

theorem drop_bit (a b c d : ℕ) :
    flipBitAt (sixCode a b (c + 1) d) (a + b + (c + 1)) = sixCode a b c (d + 1) := by
  have h := flip_split (false :: (List.replicate a true ++
    (List.replicate b false ++ List.replicate c true))) (List.replicate d false ++ [true]) true
  unfold sixCode
  rw [replicate_end c true, List.replicate_succ (n := d)]
  simpa only [List.length_cons, List.length_append, List.length_replicate, List.cons_append,
    List.append_assoc, List.nil_append, Bool.not_true, Nat.add_assoc] using h

end ThreeProblems.KProof

