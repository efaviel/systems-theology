import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallValues

/-!
# Interpolation in the excess

At a fixed order and number of preceding gaps, the two endpoints of the
admissible excess interval suffice. Every possible rank and endpoint mass
gives an affine function. Their pointwise minima and sums are concave.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 3000000

private def MixConcave (f : ℚ → ℚ) : Prop :=
  ∀ x y t : ℚ, 0 ≤ t → t ≤ 1 → t*f x+(1-t)*f y ≤ f (t*x+(1-t)*y)

private theorem mix_min {f g : ℚ → ℚ} (hf : MixConcave f) (hg : MixConcave g) :
    MixConcave (fun x => min (f x) (g x)) := by
  intro x y t ht hu
  apply le_min
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hu))).trans (hf x y t ht hu)
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hu))).trans (hg x y t ht hu)

private theorem mix_add {f g : ℚ → ℚ} (hf : MixConcave f) (hg : MixConcave g) :
    MixConcave (fun x => f x+g x) := by
  intro x y t ht hu
  linear_combination add_le_add (hf x y t ht hu) (hg x y t ht hu)

private theorem mix_correction (b j : ℚ) (g : Gap) :
    MixConcave (fun d => gapCorrection (b+d) j g) := by
  intro x y t _ _
  exact le_of_eq (by unfold gapCorrection zeroTerm; ring)

private theorem mix_rank (f : ℕ → ℚ → ℚ) (lo n : ℕ) (hf : ∀ r, MixConcave (f r)) :
    MixConcave (fun D => rankMinimum (fun r => f r D) lo n) := by
  induction n with
  | zero => exact hf lo
  | succ n ih => exact mix_min ih (hf _)

private theorem mix_sum (xs : List ℕ) (f : ℕ → ℚ → ℚ) (hf : ∀ i, MixConcave (f i)) :
    MixConcave (fun D => (xs.map (fun i => f i D)).sum) := by
  induction xs with
  | nil => intro x y t _ _; simp
  | cons a xs ih => exact mix_add (hf a) ih

private theorem smallValue_concave (R q K G : ℕ) : MixConcave (smallValue R q K G) := by
  unfold smallValue
  dsimp only
  apply mix_add
  · apply mix_add
    · intro x y t _ _
      exact le_of_eq (by unfold firstThreshold; ring)
    · apply mix_min <;> intro x y t _ _ <;> exact le_of_eq (by unfold zeroTerm; ring)
  · apply mix_sum
    intro g
    unfold smallGapBound
    dsimp only
    apply mix_rank
    intro r
    exact mix_min (mix_correction _ _ _) (mix_correction _ _ _)

theorem smallValue_between (R q K G : ℕ) (a b d : ℚ) (hl : a ≤ d) (hu : d ≤ b)
    (ha : 0 < smallValue R q K G a) (hb : 0 < smallValue R q K G b) :
    0 < smallValue R q K G d := by
  rcases eq_or_lt_of_le hl with h | h
  · rwa [← h]
  rcases eq_or_lt_of_le hu with h' | h'
  · rwa [h']
  let t := (b-d)/(b-a)
  have hba : 0 < b-a := by linarith
  have ht : 0 < t := div_pos (by linarith) hba
  have ht1 : t < 1 := (div_lt_one hba).mpr (by linarith)
  have hd : t*a+(1-t)*b = d := by
    unfold t
    field_simp
    ring
  have he := smallValue_concave R q K G a b t ht.le ht1.le
  rw [hd] at he
  exact (add_pos (mul_pos ht ha) (mul_pos (sub_pos.mpr ht1) hb)).trans_le he

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
