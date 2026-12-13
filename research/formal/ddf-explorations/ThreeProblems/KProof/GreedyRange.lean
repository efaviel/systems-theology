import KProof.GainDenominators

/-!
# Kemeny range and the conversion of a lower gain into a path length

Nonnegativity follows directly from the finite first-passage recurrence.
The upper bound uses the exact optimal pineapple selector at the same order.
-/

namespace ThreeProblems.KProof.Greedy

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

theorem graph_nonneg (c : List Bool) (hv : ValidThresholdCode c) : 0 ≤ graphK (thresholdGraph c) := by
  let G := thresholdGraph c
  let P := graphTransition G
  let M := thresholdFirstHit c
  have hdeg := (thresholdGraph_connected_and_pos_deg c hv).2.1
  have hvol := (thresholdGraph_connected_and_pos_deg c hv).2.2
  obtain ⟨hz,hr,_,hk⟩ := thresholdGraph_firstHit_recurrence_unique_and_kemeny c hv
  have hP (u v) : 0 ≤ P u v := by
    change 0 ≤ (if G.Adj u v then (1 : ℚ) else 0)/graphDegQ G u
    apply div_nonneg _ (hdeg u).le
    split <;> norm_num
  have hrow (u) : ∑ v, P u v = 1 := by
    change (∑ v, graphAdjQ G u v / graphDegQ G u) = 1
    rw [← Finset.sum_div]
    apply (div_eq_one_iff_eq (ne_of_gt (hdeg u))).mpr
    unfold graphDegQ graphAdjQ
    simp only [Matrix.of_apply, Finset.sum_boole]
    congr 1
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  have hM (u v : Fin c.length) : 0 ≤ M u v := by
    by_contra! hneg
    obtain ⟨k, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin c.length))
      (fun j => M j v) ⟨v, Finset.mem_univ v⟩
    have hkneg := lt_of_le_of_lt (hmin u (Finset.mem_univ u)) hneg
    have hne : k ≠ v := by
      rintro rfl
      change thresholdFirstHit c k k < 0 at hkneg
      rw [hz k] at hkneg
      exact (lt_irrefl _ hkneg)
    have hsum := Finset.sum_le_sum (fun w hw => mul_le_mul_of_nonneg_left (hmin w hw) (hP k w))
    rw [← Finset.sum_mul, hrow, one_mul] at hsum
    have hrec : M k v = 1 + ∑ w, P k w * M w v := hr k v hne
    linarith
  let u : Fin c.length := ⟨0, by have := hv.1; omega⟩
  rw [← (hk u).1]
  exact Finset.sum_nonneg (fun v _ => mul_nonneg (div_nonneg (hdeg v).le hvol.le) (hM u v))

theorem graph_lt_twice_order (c : List Bool) (hn : 4 ≤ c.length) (hv : ValidThresholdCode c) :
    graphK (thresholdGraph c) < 2*(c.length : ℚ) := by
  let r := optimalPineappleR c.length
  obtain ⟨hr,hrn,_,_,hm,_,_⟩ := breen_conjecture_3_13_exact_optimal_pineapple_selector c.length hn
  have h := (kemenyCode_pineapple_eq_pineappleK c.length r hr hrn).2
  apply lt_of_le_of_lt (hm c rfl hv)
  rw [h]
  let t : ℚ := ((c.length-1 : ℕ) : ℚ)
  have ht : t = (c.length : ℚ)-1 := by
    dsimp [t]
    rw [Nat.cast_sub (by omega : 1 ≤ c.length), Nat.cast_one]
  have htp : 0 < t := by
    have hn' : 4 ≤ (c.length : ℚ) := by exact_mod_cast hn
    linarith
  have hr' : 2 ≤ (r : ℚ) := by exact_mod_cast hr
  have hrn' : (r : ℚ)+1 < c.length := by exact_mod_cast hrn
  have hd : 0 < (r : ℚ)+1 := by linarith
  have hr1 : 0 < (r : ℚ)-1 := by linarith
  have hden : 0 < 2*t+r*(r-1) := by positivity
  have ha : 2/((r : ℚ)+1) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hb : t*(2*r+1)/(2*t+r*(r-1)) ≤ (2*r+1)/2 := by
    apply (div_le_iff₀ hden).mpr
    have hd' : 0 ≤ (2*(r : ℚ)+1)/2 := by positivity
    nlinarith [mul_nonneg hd' (mul_nonneg (show 0 ≤ (r : ℚ) by linarith) hr1.le)]
  change t-3+2/((r : ℚ)+1)+t*(2*r+1)/(2*t+r*(r-1)) < _
  linarith

theorem length_of_gains (n steps : ℕ) (hn : 4 ≤ n) (c : Fin (steps+1) → List Bool)
    (len : ∀ i, (c i).length = n) (valid : ∀ i, ValidThresholdCode (c i))
    (gain : ∀ i : Fin steps, 1/(12*(n : ℚ)^9) ≤ graphK (thresholdGraph (c i.succ)) -
      graphK (thresholdGraph (c i.castSucc))) : steps ≤ 24*n^10 := by
  let u : ℚ := 1/(12*(n : ℚ)^9)
  have lower (i : Fin (steps+1)) :
      (i.val : ℚ)*u + graphK (thresholdGraph (c 0)) ≤ graphK (thresholdGraph (c i)) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hi : u ≤ graphK (thresholdGraph (c i.succ)) - graphK (thresholdGraph (c i.castSucc)) := gain i
      change (i.val : ℚ)*u + _ ≤ _ at ih
      change ((i.val+1 : ℕ) : ℚ)*u + _ ≤ _
      push_cast
      linarith
  have h0 := graph_nonneg _ (valid 0)
  have hL := graph_lt_twice_order _ (by rw [len]; exact hn) (valid (Fin.last steps))
  have hend : 2*((c (Fin.last steps)).length : ℚ) = 2*n := by rw [len]
  have ht := lower (Fin.last steps)
  change (steps : ℚ)*u + _ ≤ _ at ht
  have hx : (steps : ℚ)*u < 2*n := by linarith only [h0, hL, hend, ht]
  have hnp : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  dsimp only [u] at hx
  field_simp at hx
  exact_mod_cast (show (steps : ℚ) ≤ 24*(n : ℚ)^10 by nlinarith)

#print axioms graph_nonneg
#print axioms graph_lt_twice_order
#print axioms length_of_gains

end ThreeProblems.KProof.Greedy

