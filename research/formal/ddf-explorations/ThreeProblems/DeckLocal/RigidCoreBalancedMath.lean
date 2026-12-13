import DeckLocal.RigidCorePolynomials

namespace DeckLocal.RigidCore

open Finset MvPolynomial

variable {I G : Type*} [Fintype I] [Fintype G]

private noncomputable def logChord (a x : ℕ) : ℝ :=
  Real.log a + ((x : ℝ) - a) * (Real.log ((a : ℝ)+1) - Real.log a)

private theorem logChord_left (a : ℕ) : logChord a a = Real.log a := by simp [logChord]

private theorem logChord_right (a : ℕ) : logChord a (a+1) = Real.log (a+1 : ℕ) := by
  simp [logChord]

private theorem below_logChord {a x : ℕ} (apos : 0 < a) (xpos : 0 < x)
    (hne : x ≠ a) (hne' : x ≠ a+1) : Real.log x < logChord a x := by
  have ap : 0 < (a : ℝ) := by exact_mod_cast apos
  have xp : 0 < (x : ℝ) := by exact_mod_cast xpos
  rcases lt_or_gt_of_ne hne with h | h
  · have ax : (x : ℝ) < a := by exact_mod_cast h
    have d := strictConcaveOn_log_Ioi.slope_anti_adjacent (x := (x : ℝ)) (y := (a : ℝ))
      (z := (a : ℝ)+1) xp (by simpa only [Set.mem_Ioi] using (by linarith : 0 < (a : ℝ)+1)) ax (by linarith)
    rw [show (a : ℝ)+1-a=1 by ring,div_one] at d
    have e := (lt_div_iff₀ (sub_pos.mpr ax)).mp d
    unfold logChord
    nlinarith only [e]
  · have ax : (a : ℝ)+1 < x := by exact_mod_cast (by omega : a+1 < x)
    have d := strictConcaveOn_log_Ioi.slope_anti_adjacent (x := (a : ℝ)) (y := (a : ℝ)+1)
      (z := (x : ℝ)) ap xp (by linarith) ax
    rw [show (a : ℝ)+1-a=1 by ring,div_one] at d
    have e := (div_lt_iff₀ (sub_pos.mpr ax)).mp d
    unfold logChord
    nlinarith only [e]

/-- Among positive integer vectors of fixed length and total, vectors of
two consecutive sizes maximize the product. Equality forces the same levels. -/
theorem balanced_levels {a : ℕ} (apos : 0 < a) (w v : I → ℕ)
    (src : ∀ i, w i = a ∨ w i = a+1) (hv : ∀ i, 0 < v i)
    (total : (∑ i, w i) = ∑ i, v i) (product : (∏ i, w i) = ∏ i, v i) :
    ∀ i, v i = a ∨ v i = a+1 := by
  have hw (i : I) : 0 < w i := by rcases src i with h|h <;> omega
  have lines (u : I → ℕ) :
      (∑ i, logChord a (u i)) =
      Fintype.card I * Real.log a + ((∑ i, (u i : ℝ)) - Fintype.card I * a) *
        (Real.log ((a : ℝ)+1) - Real.log a) := by
    simp [logChord,sum_add_distrib,← sum_mul,sum_sub_distrib,nsmul_eq_mul]
  have total' : (∑ i, (w i : ℝ)) = ∑ i, (v i : ℝ) := by exact_mod_cast total
  have heads : (∑ i, logChord a (w i)) = ∑ i, logChord a (v i) := by rw [lines,lines,total']
  have logs : (∑ i, Real.log (w i)) = ∑ i, Real.log (v i) := by
    rw [← Real.log_prod (fun i _ => (by exact_mod_cast (hw i).ne' : (w i : ℝ) ≠ 0)),
        ← Real.log_prod (fun i _ => (by exact_mod_cast (hv i).ne' : (v i : ℝ) ≠ 0))]
    exact congrArg Real.log (by exact_mod_cast product)
  have eq (i : I) : logChord a (w i) = Real.log (w i) := by
    rcases src i with h|h
    · rw [h,logChord_left]
    · rw [h,logChord_right]
  have le (i : I) : Real.log (v i) ≤ logChord a (v i) := by
    by_cases h : v i = a
    · rw [h,logChord_left]
    by_cases h' : v i = a+1
    · rw [h',logChord_right]
    exact (below_logChord apos (hv i) h h').le
  have same : (∑ i, Real.log (v i)) = ∑ i, logChord a (v i) :=
    logs.symm.trans ((sum_congr rfl (fun i _ => (eq i).symm)).trans heads)
  intro i
  have atPoint := (sum_eq_sum_iff_of_le fun j _ => le j).mp same i (mem_univ i)
  by_contra! no
  exact (below_logChord apos (hv i) no.1 no.2).ne atPoint

def selected (a b : ℕ) (high : Bool) := if high then b else a

private noncomputable def flagPolynomial (a b : ℕ) (high : Bool) (i : I) : MvPolynomial I ℤ :=
  if high then X i - C (a : ℤ) else C (b : ℤ) - X i

omit [Fintype I] in
private theorem flag_degree (a b : ℕ) (high : Bool) (i : I) :
    (flagPolynomial a b high i).totalDegree ≤ 1 := by
  cases high <;> simp only [flagPolynomial,Bool.false_eq_true,ite_false,ite_true] <;>
    apply (totalDegree_sub _ _).trans <;> rw [totalDegree_C,totalDegree_X] <;> decide

omit [Fintype I] in
private theorem flag_eval (a b : ℕ) (ab : a < b) (high : Bool) (u : I → ℕ)
    (hu : ∀ i, u i = a ∨ u i = b) (i : I) :
    eval (fun j => (u j : ℤ)) (flagPolynomial a b high i) =
      if u i = selected a b high then (b : ℤ)-a else 0 := by
  rcases hu i with h|h <;> cases high <;> simp [flagPolynomial,selected,h,ab.ne,ab.ne']

theorem tagged_color (perm : G → I ≃ I) (idg : G) (unit : ∀ i, perm idg i = i)
    (a b : ℕ) (ab : a < b) (high : Bool) (w v : I → ℕ) (hw : ∀ i, w i = a ∨ w i = b)
    (hv : ∀ i, v i = a ∨ v i = b) (A : Finset I) (source : ∀ i ∈ A, w i = selected a b high)
    (mom : HasMoments (fun g i => perm g i) w v A.card) :
    ∃ g, ∀ i ∈ A, v (perm g i) = selected a b high := by
  classical
  let p := ∏ i ∈ A, flagPolynomial a b high i
  have pos : 0 < (b : ℤ)-a := sub_pos.mpr (by exact_mod_cast ab)
  have degree : p.totalDegree ≤ A.card := by
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _i ∈ A, 1 := sum_le_sum fun i _ => flag_degree _ _ _ i
      _ = _ := by simp
  have evaluate (u : I → ℕ) (hu : ∀ i, u i = a ∨ u i = b) (g : G) :
      eval (fun i => (u (perm g i) : ℤ)) p =
      if ∀ i ∈ A, u (perm g i) = selected a b high then ((b : ℤ)-a)^A.card else 0 := by
    simp only [p,map_prod,flag_eval a b ab high (fun i => u (perm g i)) (fun i => hu _)]
    by_cases h : ∀ i ∈ A, u (perm g i) = selected a b high
    · rw [ite_eq_left h]
      calc
        _ = ∏ _i ∈ A, ((b : ℤ)-a) := prod_congr rfl fun i hi => ite_eq_left (h i hi)
        _ = _ := by simp
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i,hi,hd⟩ := h
      exact prod_eq_zero hi (ite_eq_right hd)
  have moment := eval_moments _ _ _ _ mom p degree
  simp_rw [evaluate w hw,evaluate v hv] at moment
  have lower := Finset.single_le_sum (s := (univ : Finset G))
    (f := fun g => if ∀ i ∈ A, w (perm g i) = selected a b high then ((b : ℤ)-a)^A.card else 0)
    (fun g _ => by split <;> positivity) (mem_univ idg)
  have atSource : ∀ i ∈ A, w (perm idg i) = selected a b high := by simpa only [unit] using source
  rw [ite_eq_left atSource] at lower
  by_contra! no
  have z : (∑ g : G, if ∀ i ∈ A, v (perm g i) = selected a b high then ((b : ℤ)-a)^A.card else 0) = 0 := by
    apply sum_eq_zero
    intro g _
    rw [ite_eq_right]
    exact fun h => let ⟨i,hi,hd⟩ := no g; hd (h i hi)
  have power := pow_pos pos A.card
  omega

noncomputable def levelCount (w : I → ℕ) (a : ℕ) : ℕ :=
  (univ.filter fun i => w i = a).card

/-- Tagging every member of the smaller level fixes the full weighting
after the two levels and total weight have been recognized. -/
theorem two_level_alignment (perm : G → I ≃ I) (idg : G) (unit : ∀ i, perm idg i = i)
    {a b : ℕ} (ab : a < b) (w v : I → ℕ) (hw : ∀ i, w i = a ∨ w i = b)
    (hv : ∀ i, v i = a ∨ v i = b) (total : (∑ i, w i) = ∑ i, v i)
    (mom : HasMoments (fun g i => perm g i) w v (min (levelCount w a) (levelCount w b))) :
    ∃ g : G, ∀ i, w i = v (perm g i) := by
  classical
  obtain ⟨high,space⟩ : ∃ high : Bool, levelCount w (selected a b high) = min (levelCount w a) (levelCount w b) := by
    rcases le_total (levelCount w a) (levelCount w b) with h|h
    · exact ⟨false,(min_eq_left h).symm⟩
    · exact ⟨true,(min_eq_right h).symm⟩
  let A := univ.filter fun i => w i = selected a b high
  have size : A.card = min (levelCount w a) (levelCount w b) := space
  obtain ⟨g,hg⟩ := tagged_color perm idg unit a b ab high w v hw hv A
    (fun i hi => (Finset.mem_filter.mp hi).2) (by rwa [size])
  have atLevel (i : I) (hi : w i = selected a b high) : v (perm g i) = selected a b high :=
    hg i (Finset.mem_filter.mpr ⟨mem_univ _,hi⟩)
  have sumEq : (∑ i, w i) = ∑ i, v (perm g i) := total.trans (Equiv.sum_comp (perm g) v).symm
  refine ⟨g,fun i => ?_⟩
  cases high with
  | false =>
    have le (j : I) : v (perm g j) ≤ w j := by
      rcases hw j with h|h
      · exact (atLevel j h).le.trans h.ge
      · rcases hv (perm g j) with h'|h' <;> omega
    exact ((sum_eq_sum_iff_of_le fun j _ => le j).mp sumEq.symm i (mem_univ i)).symm
  | true =>
    have le (j : I) : w j ≤ v (perm g j) := by
      rcases hw j with h|h
      · rcases hv (perm g j) with h'|h' <;> omega
      · exact h.le.trans (atLevel j h).ge
    exact (sum_eq_sum_iff_of_le fun j _ => le j).mp sumEq i (mem_univ i)

/-- A univariate polynomial vanishes on both candidate size levels.
Its target evaluations are nonnegative, so their common zero moment
forces the same two levels point by point. -/
theorem two_level_detection (perm : G → I ≃ I) (idg : G) (unit : ∀ i, perm idg i = i)
    (a b : ℕ) (w v : I → ℕ) (hw : ∀ i, w i = a ∨ w i = b)
    (m : ℕ) (hm : 0 < m) (sign : ∀ i, 0 ≤ ((v i : ℤ)-a)^m)
    (mom : HasMoments (fun g i => perm g i) w v (m+2)) :
    ∀ i, v i = a ∨ v i = b := by
  classical
  intro i
  let f := fun t : ℕ => (X i - C (t : ℤ) : MvPolynomial I ℤ)
  let p := f a ^ m * f b ^ 2
  have df (t : ℕ) (q : ℕ) : (f t ^ q).totalDegree ≤ q := by
    apply (totalDegree_pow _ _).trans
    have h : (f t).totalDegree ≤ 1 := (totalDegree_sub_C_le _ _).trans (by rw [totalDegree_X])
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q h
  have deg : p.totalDegree ≤ m+2 := (totalDegree_mul _ _).trans (Nat.add_le_add (df a m) (df b 2))
  have value (u : I → ℕ) (g : G) : eval (fun j => (u (perm g j) : ℤ)) p =
      ((u (perm g i) : ℤ)-a)^m * ((u (perm g i) : ℤ)-b)^2 := by simp [p,f]
  have sums := eval_moments _ _ _ _ mom p deg
  simp_rw [value] at sums
  have z (g : G) : ((w (perm g i) : ℤ)-a)^m * ((w (perm g i) : ℤ)-b)^2 = 0 := by
    rcases hw (perm g i) with h|h <;> simp [h,hm.ne']
  have zero := sums.symm.trans (sum_eq_zero fun g _ => z g)
  have each := (sum_eq_zero_iff_of_nonneg fun g _ => mul_nonneg (sign (perm g i)) (sq_nonneg _)).mp
    zero idg (mem_univ idg)
  rw [unit] at each
  rcases mul_eq_zero.mp each with left|right
  · left
    have eq : (v i : ℤ) = a := sub_eq_zero.mp (eq_zero_of_pow_eq_zero left)
    exact_mod_cast eq
  · right
    have eq : (v i : ℤ) = b := sub_eq_zero.mp (eq_zero_of_pow_eq_zero right)
    exact_mod_cast eq


#print axioms two_level_detection
#print axioms balanced_levels
#print axioms two_level_alignment

end DeckLocal.RigidCore
