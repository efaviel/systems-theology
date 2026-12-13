import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.Head

/-!
# Keeping the prefix 01 after the flip

When the initial one-run is a singleton, deleting its last bit would
destroy the prefix. Under the same small-excess hypothesis we can instead
delete the first one *after* the gap. This makes the alternative valid
even for a walk constrained to stay in the 01-prefixed subspace.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Head

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def shortBound (m b E : ℚ) : ℚ :=
  let j := b+2
  let S := (m+1)*(m+2)/2 + b*m + E
  S * headTerm 1 (m-1) (S-j) -
    (S-j) * (headTerm 1 m S + suffixHead j m E S) -
    j * (2*E^2/(j+m)*(1-1/(m-1)))

private theorem short_poly (x y E : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ E) :
    let m := x+2
    let b := y+1
    0 < shortBound m b E - (b+2)*((m+1)^3 - 4*(b*m+E)^2)/(2*(m+1)) := by
  dsimp only [shortBound, headTerm, suffixHead]
  rw [show x+2-1 = x+1 by ring]
  field_simp
  ring_nf
  positivity

theorem short_positive (m b E : ℚ) (hm : 2 ≤ m) (hb : 1 ≤ b) (he : 0 ≤ E)
    (h : 4*(b*m+E)^2 ≤ (m+1)^3) : 0 < shortBound m b E := by
  have p := short_poly (m-2) (b-1) E (by linarith) (by linarith) he
  dsimp only at p
  rw [sub_add_cancel, sub_add_cancel] at p
  apply lt_of_le_of_lt _ (sub_pos.mp p)
  have hp : 0 ≤ (m+1)^3 - 4*(b*m+E)^2 := by linarith
  have hm' : 0 < m := by linarith
  have hb' : 0 < b := by linarith
  positivity

theorem delete_after_gap_of_bound (z : ℕ) (tail : List Bool) (hl : tail.getLast? = some true)
    (hh : let m : ℚ := (tail.count true : ℚ)+1
          let S : ℚ := (onePositionsFrom 1
            (gapCode 1 (List.replicate z false ++ true :: tail)).tail).sum
          ∀ E : ℚ, 0 ≤ E → S = (m+1)*(m+2)/2 + ((z : ℚ)+1)*m + E →
            0 < shortBound m ((z : ℚ)+1) E) :
    let c := gapCode 1 (List.replicate z false ++ true :: tail)
    graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c (1+z+2))) := by
  dsimp only
  rw [flip_after_gap]
  set c := gapCode 1 (List.replicate z false ++ true :: tail)
  set d := gapCode 1 (List.replicate z false ++ false :: tail)
  set j := 1 + z + 2
  set ps := onePositionsFrom (j + 1) tail
  set m : ℚ := (ps.length : ℚ) + 1
  set b : ℚ := (z : ℚ) + 1
  set S : ℚ := ((onePositionsFrom 1 c.tail).sum : ℚ)
  set E : ℚ := ((j :: ps).sum : ℚ) - m * j - m * (m - 1) / 2
  have hpc : onePositionsFrom 1 c.tail = List.range' 1 1 ++ (j :: ps) := by
    dsimp only [c, gapCode, List.tail_cons, ps]
    rw [prefix_positions]
    simp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte, gap_zeros]
    rw [show 1 + 1 + 1 + z = j by omega]
  have hpd : onePositionsFrom 1 d.tail = List.range' 1 1 ++ ps := by
    dsimp only [d, gapCode, List.tail_cons, ps]
    rw [prefix_positions]
    simp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte, gap_zeros]
    rw [show 1 + 1 + 1 + z = j by omega]
  have hvc : ValidThresholdCode c := by
    simpa [c, gapCode] using
      valid_prefix (List.replicate 1 true ++ [false] ++ List.replicate z false ++ [true]) tail hl
  have hvd : ValidThresholdCode d := by
    simpa [d, gapCode] using
      valid_prefix (List.replicate 1 true ++ [false] ++ List.replicate z false ++ [false]) tail hl
  have hj : (j : ℚ) = b + 2 := by dsimp only [j, b]; push_cast; ring
  have hmp : ps.length = tail.count true := count_positions _ _
  have hml : 1 ≤ ps.length := by
    rw [hmp]
    exact List.count_pos_iff.mpr (List.mem_of_getLast? hl)
  have hme : (ps.length : ℚ) = m-1 := by dsimp only [m]; ring
  have he : E = excess (j+1) ps := by
    dsimp only [E, m, excess]
    rw [List.sum_cons, Nat.cast_add j ps.sum, Nat.cast_add j 1, Nat.cast_one]
    ring
  have he0 : 0 ≤ E := he.symm ▸ excess_nonneg (j+1) tail
  have hsum : S = (m+1)*(m+2)/2 + b*m + E := by
    dsimp only [S, E]
    rw [hpc, List.sum_append, Nat.cast_add, consecutive_sum, Nat.cast_one, hj]
    ring
  have hdS : ((onePositionsFrom 1 d.tail).sum : ℚ) = S - j := by
    dsimp only [S]
    rw [hpd, hpc, List.sum_append, List.sum_append, List.sum_cons]
    push_cast
    ring
  have hlenD : d.length - 1 = c.length - 1 := by
    simp only [c, d, gapCode, List.length_cons, List.length_append, List.length_replicate]
  have hK := head_graph c 1 (j :: ps) S hvc (by simp) hpc rfl
  have hD := head_graph d 1 ps (S - j) hvd hml hpd hdS
  have hmc : ((j :: ps).length : ℚ) = m := by
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, m]
  rw [hmc, Nat.cast_one] at hK
  rw [hlenD, hme, Nat.cast_one] at hD
  have hT := pair_suffix j ps (by intro hh; simp [hh] at hml) S
  change wholeCodeTeleSlope (j :: ps) * S + wholeCodeTeleConst (j :: ps) =
    suffixHead j m E S + (wholeCodeTeleSlope ps * S + wholeCodeTeleConst ps) at hT
  have hEq : S*(S-j)*(graphK (thresholdGraph d) - graphK (thresholdGraph c)) =
      S * headTerm 1 (m-1) (S-j) - (S-j)*(headTerm 1 m S + suffixHead j m E S) +
      j * wholeCodeTeleConst ps := by
    linear_combination S * hD - (S-j) * hK - (S-j) * hT
  dsimp only at hh
  rw [← hmp] at hh
  change ∀ e : ℚ, 0 ≤ e → S = (m+1)*(m+2)/2 + b*m + e → 0 < shortBound m b e at hh
  have hp := hh E he0 hsum
  have cap := tail_cap (j+1) tail ((j : ℚ)+m) E (by linarith)
    (le_of_eq he.symm) (by change (j : ℚ)+m ≤ ((j+1 : ℕ) : ℚ)+(ps.length : ℚ); rw [Nat.cast_add j 1,Nat.cast_one,hme]; linarith)
  rw [hme] at cap
  have step : shortBound m b E ≤ S*(S-j)*(graphK (thresholdGraph d) -
      graphK (thresholdGraph c)) := by
    rw [hEq]
    unfold shortBound
    dsimp only
    rw [← hj, ← hsum]
    linarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg j)]
  have hSp : 0 < S - j := by rw [← hdS]; exact (whole_code_telescoping_identity d hvd).1
  have hS : 0 < S := (whole_code_telescoping_identity c hvc).1
  exact sub_pos.mp (pos_of_mul_pos_right (hp.trans_le step) (mul_pos hS hSp).le)

theorem delete_after_gap (z : ℕ) (tail : List Bool) (hl : tail.getLast? = some true)
    (hs : let r : ℚ := (tail.count true : ℚ)+2
          let S : ℚ := (onePositionsFrom 1
            (gapCode 1 (List.replicate z false ++ true :: tail)).tail).sum
          4*(S-r*(r+1)/2)^2 ≤ r^3) :
    let c := gapCode 1 (List.replicate z false ++ true :: tail)
    graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c (1+z+2))) := by
  apply delete_after_gap_of_bound z tail hl
  dsimp only at hs ⊢
  intro E he hS
  have hm : (1 : ℚ) ≤ (tail.count true : ℚ) := by
    exact_mod_cast (List.count_pos_iff.mpr (List.mem_of_getLast? hl))
  apply short_positive _ _ _ (by linarith) (by linarith [Nat.cast_nonneg (α := ℚ) z]) he
  rw [hS] at hs
  convert hs using 1 <;> ring

private theorem initial_zeros (xs : List Bool) (h : 2 ≤ xs.count true) :
    ∃ z : ℕ, ∃ tail : List Bool, xs = List.replicate z false ++ true :: tail ∧
      1 ≤ tail.count true := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    cases a
    · obtain ⟨z,t,ht,hm⟩ := ih (by simpa using h)
      exact ⟨z+1,t, by rw [List.replicate_succ, List.cons_append, ← ht], hm⟩
    · exact ⟨0,xs,rfl,by simpa using h⟩

theorem preserve_short_of_bound (tail : List Bool) (hl : tail.getLast? = some true)
    (hq : 2 ≤ tail.count true)
    (hs : let m : ℚ := tail.count true
          let S : ℚ := (onePositionsFrom 1 (gapCode 1 tail).tail).sum
          ∀ b : ℕ, ∀ E : ℚ, 1 ≤ b → 0 ≤ E → S = (m+1)*(m+2)/2 + (b : ℚ)*m + E →
            0 < shortBound m b E) :
    ∃ i : ℕ, 2 ≤ i ∧ i+1 < (gapCode 1 tail).length ∧
      graphK (thresholdGraph (gapCode 1 tail)) <
      graphK (thresholdGraph (flipBitAt (gapCode 1 tail) i)) := by
  obtain ⟨z,t,rfl,hm⟩ := initial_zeros tail hq
  have hlen := hm.trans (List.count_le_length (a := true) (l := t))
  have hne : t ≠ [] := List.length_pos_iff.mp hlen
  rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hne] at hl
  refine ⟨1+z+2, by omega, ?_, delete_after_gap_of_bound z t hl ?_⟩
  · simp only [gapCode, List.length_cons, List.length_append, List.length_replicate]
    omega
  · dsimp only at hs ⊢
    have hc : (List.replicate z false ++ true :: t).count true = t.count true + 1 := by
      rw [List.count_append, List.count_eq_zero_of_not_mem (by simp)]
      simp
    rw [hc, Nat.cast_add, Nat.cast_one] at hs
    simpa only [Nat.cast_add, Nat.cast_one] using (fun e he hd => hs (z+1) e (by omega) he (by simpa only [Nat.cast_add, Nat.cast_one] using hd))

theorem preserve_short (tail : List Bool) (hl : tail.getLast? = some true)
    (hq : 2 ≤ tail.count true)
    (hs : let r : ℚ := 1 + (tail.count true : ℚ)
          let S : ℚ := (onePositionsFrom 1 (gapCode 1 tail).tail).sum
          4*(S-r*(r+1)/2)^2 ≤ r^3) :
    ∃ i : ℕ, 2 ≤ i ∧ i+1 < (gapCode 1 tail).length ∧
      graphK (thresholdGraph (gapCode 1 tail)) <
      graphK (thresholdGraph (flipBitAt (gapCode 1 tail) i)) := by
  obtain ⟨z,t,rfl,hm⟩ := initial_zeros tail hq
  have hlen := hm.trans (List.count_le_length (a := true) (l := t))
  have hne : t ≠ [] := List.length_pos_iff.mp hlen
  rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hne] at hl
  refine ⟨1+z+2, by omega, ?_, delete_after_gap z t hl ?_⟩
  · simp only [gapCode, List.length_cons, List.length_append, List.length_replicate]
    omega
  · dsimp only at hs ⊢
    have hc : (List.replicate z false ++ true :: t).count true = t.count true + 1 := by
      rw [List.count_append, List.count_eq_zero_of_not_mem (by simp)]
      simp
    rw [hc, Nat.cast_add, Nat.cast_one,
      show (1 : ℚ) + ((t.count true : ℚ)+1) = t.count true + (2 : ℚ) by ring] at hs
    exact hs

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Head
