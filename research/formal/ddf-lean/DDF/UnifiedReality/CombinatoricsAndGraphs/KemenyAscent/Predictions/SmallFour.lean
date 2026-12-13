import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Preserving

/-!
# Preserving ascent with three or four dominating vertices

The first gap leaves two or three ones. Their zero-run lengths determine
the complete code because the final vertex is a one. Its position sum
bounds these lengths. The comparisons below use the whole-code
telescoping identity at each of the eligible flip positions.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private def tail2 (b c : ℕ) : List Bool :=
  List.replicate b false ++ true :: (List.replicate c false ++ [true])

private def tail3 (b c d : ℕ) : List Bool :=
  List.replicate b false ++ true :: tail2 c d

private def tele (code : List Bool) : ℚ :=
  let ps := onePositionsFrom 1 code.tail
  let r : ℚ := ps.length
  let s : ℚ := ps.sum
  (r*(r-1)/4 + wholeCodeTeleSum s ps)/s

private theorem tele_eq (code : List Bool) (hv : ValidThresholdCode code) :
    tele code = graphK (thresholdGraph code) - ((code.length-1 : ℕ) : ℚ) + 1/2 := by
  obtain ⟨hp,_,he⟩ := whole_code_telescoping_identity code hv
  rw [graphK_thresholdGraph_eq_kemenyCode code hv]
  unfold tele
  rw [div_eq_iff hp.ne']
  linear_combination -he

private def good (code : List Bool) (indices : List ℕ) : Bool :=
  indices.any fun i => decide (2 ≤ i ∧ i+1 < code.length ∧ tele code < tele (flipBitAt code i))

private theorem good_ascent (code : List Bool) (hv : ValidThresholdCode code)
    (indices : List ℕ) (hg : good code indices = true) : HasPreservingAscent code := by
  obtain ⟨i,_,hi,hj,he⟩ := (show ∃ i ∈ indices, 2 ≤ i ∧ i+1 < code.length ∧
    tele code < tele (flipBitAt code i) by simpa [good, List.any_eq_true] using hg)
  obtain ⟨hlen,hv'⟩ := legal code hv i hj
  have hl : (((flipBitAt code i).length-1 : ℕ) : ℚ) = ((code.length-1 : ℕ) : ℚ) := by rw [hlen]
  rw [tele_eq _ hv,tele_eq _ hv',hl] at he
  exact ⟨i,hi,hj,by linarith only [he]⟩

private def check2 (a budget : ℕ) : Bool :=
  (List.range (budget+1)).all fun b =>
    (List.range (budget+1)).all fun c =>
      decide (budget < 2*b+c) ||
        good (gapCode a (tail2 b c)) [a+1,a+b+2]

private def check3 (budget : ℕ) : Bool :=
  (List.range (budget+1)).all fun b =>
    (List.range (budget+1)).all fun c =>
      (List.range (budget+1)).all fun d =>
        decide (budget < 3*b+2*c+d) ||
          good (gapCode 1 (tail3 b c d)) [2,b+3,b+c+4]

private theorem rowA : check2 1 6 = true := by decide +kernel
private theorem rowB : check2 2 11 = true := by decide +kernel
private theorem rowC : check3 10 = true := by decide +kernel

private theorem checked_two (a b c budget : ℕ) (hr : check2 a budget = true)
    (hp : 2*b+c ≤ budget) (hv : ValidThresholdCode (gapCode a (tail2 b c))) :
    HasPreservingAscent (gapCode a (tail2 b c)) := by
  simp only [check2,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at hr
  exact good_ascent _ hv _ ((hr b (by omega) c (by omega)).resolve_left (by omega))

private theorem checked_three (b c d budget : ℕ) (hr : check3 budget = true)
    (hp : 3*b+2*c+d ≤ budget) (hv : ValidThresholdCode (gapCode 1 (tail3 b c d))) :
    HasPreservingAscent (gapCode 1 (tail3 b c d)) := by
  simp only [check3,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at hr
  exact good_ascent _ hv _ ((hr b (by omega) c (by omega) d (by omega)).resolve_left (by omega))

private theorem starts_zero_run (xs : List Bool) (hc : 0 < xs.count true) :
    ∃ (b : ℕ) (ys : List Bool), xs = List.replicate b false ++ true :: ys := by
  induction xs with
  | nil => simp at hc
  | cons x xs ih =>
    cases x with
    | true => exact ⟨0,xs,rfl⟩
    | false =>
      obtain ⟨b,ys,he⟩ := ih (by simpa using hc)
      exact ⟨b+1,ys,by rw [he,List.replicate_succ,List.cons_append]⟩

private theorem split_tail (xs : List Bool) (hc : 2 ≤ xs.count true)
    (hl : xs.getLast? = some true) :
    ∃ (b : ℕ) (ys : List Bool), xs = List.replicate b false ++ true :: ys ∧
      ys.getLast? = some true ∧ xs.count true = ys.count true + 1 := by
  obtain ⟨b,ys,rfl⟩ := starts_zero_run xs (by omega)
  have he : (List.replicate b false ++ true :: ys).count true = ys.count true + 1 := by
    simp [List.count_replicate]
  have hn : ys ≠ [] := by rintro rfl; simp [he] at hc
  exact ⟨b,ys,rfl,by
    rwa [List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_cons_of_ne_nil hn] at hl, he⟩

private theorem mass2 (p b c : ℕ) :
    (onePositionsFrom p (tail2 b c)).sum = 2*p+2*b+1+c := by
  simp [tail2,gap_zeros,onePositionsFrom]
  omega

private theorem mass3 (p b c d : ℕ) :
    (onePositionsFrom p (tail3 b c d)).sum = 3*p+3*b+2*c+d+3 := by
  simp [tail3,gap_zeros,onePositionsFrom,mass2]
  omega

private theorem mass_head (a : ℕ) (tail : List Bool) :
    (onePositionsFrom 1 (gapCode a tail).tail).sum =
      (List.range' 1 a).sum + (onePositionsFrom (a+2) tail).sum := by
  simp only [gapCode,List.tail_cons,prefix_positions,List.sum_append,onePositionsFrom,
    Bool.false_eq_true,↓reduceIte]
  rw [show 1 + a + 1 = a+2 by omega]

theorem small_four (a : ℕ) (tail : List Bool) (ha : 1 ≤ a) (hl : tail.getLast? = some true)
    (hq : 2 ≤ tail.count true) (h4 : a + tail.count true ≤ 4)
    (hs : let R : ℚ := (a : ℚ)+tail.count true
          ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) < R*(R+2)) :
    HasPreservingAscent (gapCode a tail) := by
  have hv : ValidThresholdCode (gapCode a tail) := by
    simpa only [gapCode,List.append_assoc,List.singleton_append] using
      valid_prefix (List.replicate a true ++ [false]) tail hl
  have hs' : (onePositionsFrom 1 (gapCode a tail).tail).sum <
      (a+tail.count true)*(a+tail.count true+2) := by
    apply (Nat.cast_lt (α := ℚ)).mp
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hs
  obtain ⟨b,ys,he,hy,hc⟩ := split_tail tail hq hl
  by_cases h2 : tail.count true = 2
  · obtain ⟨c,hr⟩ := sole_hub ys hy (by omega)
    have ht : tail = tail2 b c := by rw [he,hr]; rfl
    rw [h2,ht,mass_head,mass2] at hs'
    rw [ht] at hv ⊢
    rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
    · apply checked_two 1 b c 6 rowA _ hv
      norm_num [List.range'_succ] at hs'
      omega
    · apply checked_two 2 b c 11 rowB _ hv
      norm_num [List.range'_succ] at hs'
      omega
  · have ha' : a = 1 := by omega
    have h3 : tail.count true = 3 := by omega
    obtain ⟨c,zs,hf,hz,hc'⟩ := split_tail ys (by omega) hy
    obtain ⟨d,hr⟩ := sole_hub zs hz (by omega)
    have ht : tail = tail3 b c d := by rw [he,hf,hr]; rfl
    rw [ha',h3,ht,mass_head,mass3] at hs'
    rw [ha',ht] at hv ⊢
    apply checked_three b c d 10 rowC _ hv
    norm_num [List.range'_succ] at hs'
    omega

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions
