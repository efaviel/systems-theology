import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.FirstGap

/-!
# A necessary volume excess at a one-bit maximum

For a code beginning with a zero, a positive run of ones, then a zero,
write R for its number of ones, S for the sum of their zero-based positions
and D = S - R(R+1)/2. If R ≥ 9 and 4D² ≤ R³ then deleting the last initial
one is strictly improving. The proof bounds the entire suffix correction
by a telescoping sum and certifies a quadratic by two square completions.
It also covers a first run of length one, in which case the flip changes
the second bit. No assumption on graph K outside the the core combinatorics layer identity.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Head

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

set_option maxHeartbeats 3200000

def excess (p : ℕ) (ps : List ℕ) : ℚ :=
  (ps.sum : ℚ) - ps.length * (p : ℚ) - (ps.length : ℚ) * (ps.length - (1 : ℚ)) / 2

lemma cons_excess (p : ℕ) (ps : List ℕ) :
    excess p (p :: ps) = excess (p+1) ps := by
  simp only [excess, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
  ring

lemma shift_excess (p : ℕ) (ps : List ℕ) :
    excess p ps = excess (p+1) ps + ps.length := by
  simp only [excess, Nat.cast_add, Nat.cast_one]
  ring

theorem excess_nonneg (p : ℕ) (xs : List Bool) :
    0 ≤ excess p (onePositionsFrom p xs) := by
  induction xs generalizing p with
  | nil => simp [onePositionsFrom, excess]
  | cons b xs ih =>
    cases b
    · simp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte]
      rw [shift_excess]
      exact add_nonneg (ih _) (by positivity)
    · simp only [onePositionsFrom, ↓reduceIte, cons_excess]
      exact ih _

private lemma split_coeff (E Q m : ℚ) (hQ : 0 < Q) (hm : 0 < m) :
    2 * E ^ 2 / (Q * ((m+1) * m)) + 2 * E^2 / Q * (1 - 1/m) =
      2 * E^2 / Q * (1 - 1/(m+1)) := by
  field_simp
  ring

/-- Sharp worst case for the residual. Concentrating all excess at the final
one maximizes every numerator and minimizes the corresponding denominator. -/
theorem tail_cap (p : ℕ) (xs : List Bool) (Q E : ℚ)
    (hQ : 0 < Q) (hE : excess p (onePositionsFrom p xs) ≤ E)
    (hq : Q ≤ (p : ℚ) + (onePositionsFrom p xs).length) :
    -wholeCodeTeleConst (onePositionsFrom p xs) ≤
      2 * E^2 / Q * (1 - 1/((onePositionsFrom p xs).length : ℚ)) := by
  induction xs generalizing p with
  | nil =>
    simp only [onePositionsFrom, wholeCodeTeleConst, List.length_nil, Nat.cast_zero,
      div_zero, sub_zero, neg_zero, mul_one]
    positivity
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte] at *
      rw [shift_excess] at hE
      apply ih
      · exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hE
      · rw [Nat.cast_add, Nat.cast_one]
        linarith
    | true =>
      simp only [onePositionsFrom, ↓reduceIte, cons_excess] at *
      have hp := excess_nonneg (p+1) xs
      have ht := ih (p+1) hE (by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hq ⊢
        linarith)
      generalize onePositionsFrom (p+1) xs = ps at *
      cases ps with
      | nil => simp [wholeCodeTeleConst]
      | cons a l =>
        let m : ℚ := ((a :: l).length : ℚ)
        have hm : 0 < m := by simp [m]; positivity
        rw [show ((p :: a :: l).length : ℚ) = m + 1 by simp [m]] at hq ⊢
        rw [← split_coeff E Q m hQ hm]
        have hor : excess p (p :: a :: l) ≤ E := by rwa [cons_excess]
        have nonneg : 0 ≤ excess p (p :: a :: l) := by rwa [cons_excess]
        have he :
            -wholeCodeTeleConst (p :: a :: l) =
              2 * (excess p (p :: a :: l))^2 / (((p : ℚ) + (m+1)) * ((m+1)*m)) +
              -wholeCodeTeleConst (a :: l) := by
          simp only [wholeCodeTeleConst, excess, m, List.length_cons, Nat.cast_add,
            Nat.cast_one, add_sub_cancel_right]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        rw [he]
        apply add_le_add _ ht
        gcongr

private def C₀ (r q : ℚ) :=
  4*q^2*r - 3*q*r^2 - 5*q*r - 4*q + r^3 - r^2 - 2*r

private def C₁ (r q : ℚ) :=
  8*q^2*r + 2*q^2 - 2*q*r^2 - 6*q*r - 6*q + r^3 - r

private theorem head_coeffs (r q : ℚ) (hr : 9 ≤ r) : 0 < C₀ r q ∧ 0 < C₁ r q := by
  set z := r-9 with hz
  have hn : 0 ≤ z := by linarith
  have e₀ : 16*r*C₀ r q =
      (8*r*q - 3*r^2 - 5*r - 4)^2 +
      (7*z^4 + 206*z^3 + 2079*z^2 + 7736*z + 5456) := by
    rw [hz]; unfold C₀; ring
  have e₁ : (32*r+8)*C₁ r q =
      ((16*r+4)*q - 2*r^2 - 6*r - 6)^2 +
      (28*z^4 + 992*z^3 + 13084*z^2 + 76024*z + 163836) := by
    rw [hz]; unfold C₁; ring
  have hr' : 0 < r := by linarith
  constructor
  · have h : 0 < 16*r*C₀ r q := by rw [e₀]; positivity
    exact pos_of_mul_pos_right h (by positivity)
  · have h : 0 < (32*r+8)*C₁ r q := by rw [e₁]; positivity
    exact pos_of_mul_pos_right h (by positivity)

theorem volume_gate (r q e : ℚ) (hr : 9 ≤ r) (hq : 0 < q) (he : 0 ≤ e)
    (small : 4*(q+e)^2 ≤ r^3) :
    gapFloor (r-1) q (r*(r-1)/2 + 2*q + e) + 2*e^2/(r+2)*(1-1/q) < 0 := by
  have hr' : 0 < r := by linarith
  have c := head_coeffs r q hr
  have hpos : 0 < 3*q*r + 2*q + r^2 - r - 2 := by nlinarith
  have eq : -(gapFloor (r-1) q (r*(r-1)/2 + 2*q + e) + 2*e^2/(r+2)*(1-1/q)) =
      (r^3-4*(q+e)^2)/(2*r) + C₀ r q/(2*r*(r+1)) +
      e*C₁ r q/(2*q*r*(r+1)) +
      e^2*(3*q*r + 2*q + r^2 - r - 2)/(q*r*(r+1)*(r+2)) := by
    unfold C₀ C₁ gapFloor
    rw [sub_add_cancel, show r - 1 + 2 = r + 1 by ring]
    field_simp
    ring
  have ha : 0 ≤ r^3 - 4*(q+e)^2 := by linarith
  have hc₀ := c.1
  have hc₁ := c.2
  apply neg_pos.mp
  rw [eq]
  positivity

private theorem prefix_length (p : ℕ) (xs : List Bool) :
    (onePositionsFrom p xs).length = xs.count true := by
  induction xs generalizing p with
  | nil => simp [onePositionsFrom]
  | cons b xs ih => cases b <;> simp [onePositionsFrom, ih]

private theorem run_mass (a p : ℕ) (tail : List Bool) :
    ((onePositionsFrom p (List.replicate a true ++ tail)).sum : ℚ) =
      a * (p : ℚ) + (a : ℚ) * (a - (1 : ℚ)) / 2 +
        (onePositionsFrom (p+a) tail).sum := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    simp only [List.replicate_succ, List.cons_append, onePositionsFrom, ↓reduceIte,
      List.sum_cons, Nat.cast_add, ih, Nat.cast_one]
    rw [show p+1+a = p+(a+1) by omega]
    ring

private theorem flip_here (xs ys : List Bool) (b : Bool) :
    flipBitAt (xs ++ b :: ys) xs.length = xs ++ (!b) :: ys := by
  have hd : (xs ++ b :: ys).drop (xs.length+1) = ys := by
    rw [show xs ++ b :: ys = (xs ++ [b]) ++ ys by simp,
      show xs.length+1 = (xs ++ [b]).length by simp, List.drop_left]
  simp [flipBitAt, hd]

private theorem delete_initial_end_raw (a : ℕ) (xs : List Bool) (hl : xs.getLast? = some true)
    (h : let q : ℚ := xs.count true
         let r := (a : ℚ)+1+q
         let D := ((onePositionsFrom 1 (gapCode (a+1) xs).tail).sum : ℚ) - r*(r+1)/2
         ∀ e : ℚ, 0 ≤ e → D = q+e →
           gapFloor (r-1) q (r*(r-1)/2+2*q+e) + 2*e^2/(r+2)*(1-1/q) < 0) :
    graphK (thresholdGraph (gapCode (a+1) xs)) <
      graphK (thresholdGraph (flipBitAt (gapCode (a+1) xs) (a+1))) := by
  let q : ℚ := xs.count true
  let r : ℚ := (a : ℚ)+1+q
  let ps := onePositionsFrom (a+3) xs
  let e := excess (a+3) ps
  let c := gapCode a (false::xs)
  let u := gapCode (a+1) xs
  have bp : u = (false::List.replicate a true) ++ true :: false :: xs := by
    simp only [u, gapCode, List.cons_append]
    rw [List.replicate_add]
    simp
  have f₀ : flipBitAt u (a+1) = c := by
    simpa only [bp, List.length_cons, List.length_replicate, Bool.not_true, c, gapCode,
      List.cons_append] using flip_here (false :: List.replicate a true) (false :: xs) true
  have f₁ : flipBitAt c (a+1) = u := by
    simpa only [bp, List.length_cons, List.length_replicate, Bool.not_false, c, gapCode,
      List.cons_append] using flip_here (false :: List.replicate a true) (false :: xs) false
  have ll : (false::xs).getLast? = some true := by
    rw [List.getLast?_cons_of_ne_nil (by rintro rfl; simp at hl), hl]
  have hq : 0 < q := by
    have pos := List.count_pos_iff.mpr (List.mem_of_getLast? hl)
    dsimp [q]
    exact_mod_cast pos
  have he : 0 ≤ e := excess_nonneg (a+3) xs
  have hlen : (ps.length : ℚ) = q := by simp [ps, q, prefix_length]
  have hcap : -wholeCodeTeleConst ps ≤ 2*e^2/(r+2)*(1-1/q) := by
    rw [← hlen]
    apply tail_cap (a+3) xs (r+2) e (by dsimp only [r]; positivity) le_rfl
    rw [show ((onePositionsFrom (a+3) xs).length : ℚ) = q from hlen]
    dsimp only [r]
    push_cast
    linarith
  have heq : e = (ps.sum : ℚ) - q*((a : ℚ)+3) - q*(q-1)/2 := by
    dsimp only [e,excess]
    rw [hlen];push_cast;rfl
  have hsum : ((onePositionsFrom 1 u.tail).sum : ℚ) = r*(r+1)/2+q+e := by
    simp only [u, gapCode, List.tail_cons, run_mass, onePositionsFrom, Bool.false_eq_true,
      ↓reduceIte]
    rw [show 1+(a+1)+1=a+3 by omega]
    change _ + (ps.sum : ℚ) = _
    rw [heq]
    dsimp only [r]
    push_cast
    ring
  have hc : ((onePositionsFrom 1 c.tail).sum : ℚ) = r*(r-1)/2+2*q+e := by
    simp only [c, gapCode, List.tail_cons, run_mass, onePositionsFrom, Bool.false_eq_true,
      ↓reduceIte]
    rw [show 1+a+1+1=a+3 by omega]
    change _ + (ps.sum : ℚ) = _
    rw [heq]
    dsimp only [r]
    push_cast
    ring
  have gate := h e he (by change ((onePositionsFrom 1 u.tail).sum : ℚ)-r*(r+1)/2 = q+e; rw [hsum]; ring)
  have neg : gapFloor (r-1) q (r*(r-1)/2+2*q+e) - wholeCodeTeleConst ps < 0 := by
    linarith only [hcap,gate]
  have gain := first_gap_gain a (false::xs) ll
  dsimp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte] at gain
  have hcount : (false::xs).count true = xs.count true := by simp
  rw [hcount, show (a : ℚ) + xs.count true = r-1 by dsimp only [r,q]; ring,
      f₁, hc] at gain
  change graphK (thresholdGraph u) < graphK (thresholdGraph (flipBitAt u (a+1)))
  rw [f₀]
  have prod := mul_neg_of_pos_of_neg (show 0 < (a : ℚ)+1 by positivity) neg
  have fall := lt_of_eq_of_lt gain prod
  have hv : 0 ≤ r*(r-1)/2+2*q+e := by nlinarith
  by_contra! hle
  exact (not_lt_of_ge (mul_nonneg (mul_nonneg hv (by positivity)) (sub_nonneg.mpr hle))) fall

theorem delete_initial_end_of_bound (a : ℕ) (xs : List Bool) (hl : xs.getLast? = some true)
    (h : let q : ℚ := xs.count true
         let r := (a : ℚ)+1+q
         let D := ((onePositionsFrom 1 (gapCode (a+1) xs).tail).sum : ℚ) - r*(r+1)/2
         gapFloor (r-1) q (r*(r-1)/2+q+D) + 2*(D-q)^2/(r+2)*(1-1/q) < 0) :
    graphK (thresholdGraph (gapCode (a+1) xs)) <
      graphK (thresholdGraph (flipBitAt (gapCode (a+1) xs) (a+1))) := by
  apply delete_initial_end_raw a xs hl
  dsimp only at h ⊢
  intro e _ hd
  rw [hd, add_sub_cancel_left, show ((a : ℚ)+1+xs.count true)*(((a : ℚ)+1+xs.count true)-1)/2+
      xs.count true+(xs.count true+e) = (((a : ℚ)+1+xs.count true)*(((a : ℚ)+1+xs.count true)-1)/2+
      2*xs.count true+e) by ring] at h
  exact h

theorem delete_initial_end (a : ℕ) (xs : List Bool) (hl : xs.getLast? = some true)
    (hr : 9 ≤ a+1+xs.count true)
    (hs : let r : ℚ := (a : ℚ)+1+xs.count true
          let S : ℚ := (onePositionsFrom 1 (gapCode (a+1) xs).tail).sum
          4 * (S-r*(r+1)/2)^2 ≤ r^3) :
    graphK (thresholdGraph (gapCode (a+1) xs)) <
      graphK (thresholdGraph (flipBitAt (gapCode (a+1) xs) (a+1))) := by
  apply delete_initial_end_raw a xs hl
  dsimp only at hs ⊢
  intro e he hd
  rw [hd] at hs
  apply volume_gate _ _ _ _ _ he hs
  · exact_mod_cast hr
  · exact_mod_cast (List.count_pos_iff.mpr (List.mem_of_getLast? hl))

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Head
