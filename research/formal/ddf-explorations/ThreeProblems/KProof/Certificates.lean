import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

/-!
# Single-bit gain certificates for six runs with one terminal vertex

Here `a,b,c,d` are the four interior lengths in `0 1^a 0^b 1^c 0^d 1`.
The polynomial `deletion` is the positive-denominator numerator of the
deletion gain at the last bit of the second one-run. The polynomial
`combined` cancels the original Kemeny value from the two candidate gains.
-/

namespace ThreeProblems.KProof

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

def volume (a b c d : ℚ) : ℚ :=
  let r := a + c + 1
  r * (r + 1) / 2 + (c + 1) * b + d

def scaledScore (a b c d : ℚ) : ℚ :=
  let r := a + c + 1
  let j := a + b + c
  let v := volume a b c d
  r * (r - 1) / 4 + a * ((c + 1) * b + d) / (c + 1) - a * v / (r + 1) +
    (2 * d * (v - d) * c / (c + 1) - c * v) / (j + 2)

/-- Four times the original scaled score with denominators cleared. -/
def originalNum (a b c d : ℚ) : ℚ :=
  let r := a + c + 1
  let j := a + b + c
  let v := volume a b c d
  (c + 1) * (r + 1) * (j + 2) * r * (r - 1) +
    4 * a * ((c + 1) * b + d) * (r + 1) * (j + 2) -
    4 * a * v * (c + 1) * (j + 2) +
    4 * (2 * d * (v - d) * c - c * v * (c + 1)) * (r + 1)

/-- Cleared difference of the two scaled scores for a deletion. -/
def dropNum (a b c d : ℚ) : ℚ :=
  let r := a + c + 1
  let j := a + b + c
  let u := c + 1
  let v := volume a b c d
  (-(r - 1)) * c * u * r * (r + 1) * (j + 1) * (j + 2) +
    2 * a * (d + u) * r * (r + 1) * (j + 1) * (j + 2) +
    2 * a * (j * (r + 1) - v) * c * u * (j + 1) * (j + 2) +
    2 * (2 * (d + 1) * (v - j - d - 1) * (c - 1) - (c - 1) * (v - j) * c) *
      u * r * (r + 1) * (j + 2) -
    2 * (2 * d * (v - d) * c - c * v * u) * c * r * (r + 1) * (j + 1)

def deletion (a b c d : ℚ) : ℚ :=
  let r := a + c + 1
  let j := a + b + c
  2 * volume a b c d * dropNum a b c d +
    j * c * r * (j + 1) * originalNum a b c d

def combined (a b c d : ℚ) : ℚ :=
  let r := a + c + 1
  let j := a + b + c
  let u := c + 1
  let v := volume a b c d
  (r + 2) * dropNum a b c d +
    j * c * r * (j + 1) * (
      2 * (r + u + 2) * v * (j + 2) -
      (a + 3 * u) * (r + 1) * (r + 2) * (j + 2) -
      2 * (a + 1) * u * (r + 1) * (j + 2) +
      2 * (2 * d * c - c * u) * (r + 1) * (r + 2))

private theorem lower_left (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < deletion (x + 1) (y + 1) (z + 1) 0 := by
  unfold deletion originalNum dropNum volume
  dsimp only
  ring_nf
  positivity


private theorem lower_right (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < deletion (x + 1) (y + 1) (z + 1) (x + 1 + (z + 1) + 1) := by
  unfold deletion originalNum dropNum volume
  dsimp only
  ring_nf
  positivity

/-- The mixed coefficient of the deletion numerator in the degree-two
Bernstein basis, multiplied by two. -/
def mixed (a b c : ℚ) : ℚ :=
  let r := a + c + 1
  let j := a + b + c
  2 * (volume a b c 0 * dropNum a b c r + volume a b c r * dropNum a b c 0) +
    j * c * r * (j + 1) * (originalNum a b c 0 + originalNum a b c r)

private theorem lower_mixed (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < mixed (x + 1) (y + 1) (z + 1) := by
  unfold mixed originalNum dropNum volume
  dsimp only
  ring_nf
  positivity

private theorem affine_volume (a b c d t : ℚ) :
    t * volume a b c d = (t - d) * volume a b c 0 + d * volume a b c t := by
  unfold volume
  ring

private theorem affine_original (a b c d t : ℚ) :
    t * originalNum a b c d = (t - d) * originalNum a b c 0 + d * originalNum a b c t := by
  unfold originalNum volume
  ring

private theorem affine_drop (a b c d t : ℚ) :
    t * dropNum a b c d = (t - d) * dropNum a b c 0 + d * dropNum a b c t := by
  unfold dropNum volume
  ring

private theorem bernstein (a b c d : ℚ) :
    let r := a + c + 1
    r ^ 2 * deletion a b c d =
      (r - d) ^ 2 * deletion a b c 0 + (r - d) * d * mixed a b c +
      d ^ 2 * deletion a b c r := by
  dsimp only
  unfold deletion mixed
  dsimp only
  generalize hr : a + c + 1 = r
  generalize hj : a + b + c = j
  have hv := affine_volume a b c d r
  have ho := affine_original a b c d r
  have hd := affine_drop a b c d r
  clear hr hj
  linear_combination
    2 * (r * dropNum a b c d) * hv +
    2 * ((r - d) * volume a b c 0 + d * volume a b c r) * hd +
    (j * c * r * (j + 1)) * r * ho

/-- When the last zero-run is short, deleting the last nonfinal one wins. -/
theorem deletion_pos (a b c d : ℚ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 0 < d) (hs : d ≤ a + c + 1) : 0 < deletion a b c d := by
  have hx := sub_nonneg.mpr ha
  have hy := sub_nonneg.mpr hb
  have hz := sub_nonneg.mpr hc
  have h0 := lower_left _ _ _ hx hy hz
  have h1 := lower_mixed _ _ _ hx hy hz
  have h2 := lower_right _ _ _ hx hy hz
  simp only [sub_add_cancel] at h0 h1 h2
  have hp := sub_nonneg.mpr hs
  have hq : 0 < (a + c + 1) ^ 2 * deletion a b c d := by
    rw [bernstein]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (sq_nonneg _) h0.le)
        (mul_nonneg (mul_nonneg hp hd.le) h1.le))
      (mul_pos (sq_pos_of_pos hd) h2)
  exact pos_of_mul_pos_right hq (sq_nonneg _)

/-- At the transition `d = r` the only exceptional integral triple is
`(a,b,c) = (1,1,1)`. The two squares absorb the mixed negative coefficients. -/
private theorem edge_pos (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx2 : x ≤ x ^ 2) (hz2 : z ≤ z ^ 2) (hs : 1 ≤ x + y + z) :
    0 < combined (x + 1) (y + 1) (z + 1) (x + 1 + (z + 1) + 1) := by
  let bonus := x ^ 4 * z ^ 2 * ((y - x - 1) ^ 2 + (x - 1) ^ 2) +
    2500 * (x + y + z - 1) + 2000 * (x ^ 2 - x) + 1200 * (x ^ 3 - x) +
    3000 * (z ^ 2 - z) + 4000 * (z ^ 3 - z) + 1400 * (x ^ 2 - x) * z
  have hx3 : 0 ≤ x ^ 3 - x := by nlinarith [mul_le_mul_of_nonneg_right hx2 hx]
  have hz3 : 0 ≤ z ^ 3 - z := by nlinarith [mul_le_mul_of_nonneg_right hz2 hz]
  have hxn := sub_nonneg.mpr hx2
  have hzn := sub_nonneg.mpr hz2
  have hsn := sub_nonneg.mpr hs
  have hbonus : 0 ≤ bonus := by unfold bonus; positivity
  apply lt_of_le_of_lt hbonus
  apply sub_pos.mp
  unfold combined dropNum volume bonus
  dsimp only
  ring_nf
  positivity

private theorem upper_slope (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 < combined (x + 1) (y + 1) (z + 1) 1 -
      combined (x + 1) (y + 1) (z + 1) 0 := by
  unfold combined dropNum volume
  dsimp only
  ring_nf
  positivity

private theorem affine_combined (a b c d t : ℚ) :
    combined a b c d = combined a b c t +
      (d - t) * (combined a b c 1 - combined a b c 0) := by
  unfold combined
  have ha (w : ℚ) : dropNum a b c w =
      (1 - w) * dropNum a b c 0 + w * dropNum a b c 1 := by
    simpa only [one_mul] using affine_drop a b c w 1
  rw [ha d, ha t]
  unfold volume
  ring

/-- For longer last gaps at least one of the two weighted gains is positive. -/
theorem combined_pos (x y z : ℕ) (d : ℚ) (hs : 1 ≤ x + y + z)
    (hd : (x : ℚ) + 1 + ((z : ℚ) + 1) + 1 ≤ d) :
    0 < combined ((x : ℚ) + 1) ((y : ℚ) + 1) ((z : ℚ) + 1) d := by
  have hx : (0 : ℚ) ≤ x := Nat.cast_nonneg _
  have hy : (0 : ℚ) ≤ y := Nat.cast_nonneg _
  have hz : (0 : ℚ) ≤ z := Nat.cast_nonneg _
  have hx2 : (x : ℚ) ≤ (x : ℚ) ^ 2 := by exact_mod_cast (show x ≤ x ^ 2 from Nat.le_self_pow two_ne_zero x)
  have hz2 : (z : ℚ) ≤ (z : ℚ) ^ 2 := by exact_mod_cast (show z ≤ z ^ 2 from Nat.le_self_pow two_ne_zero z)
  rw [affine_combined _ _ _ _ ((x : ℚ) + 1 + ((z : ℚ) + 1) + 1)]
  exact add_pos_of_pos_of_nonneg
    (edge_pos _ _ _ hx hy hz hx2 hz2 (by exact_mod_cast hs))
    (mul_nonneg (sub_nonneg.mpr hd) (upper_slope _ _ _ hx hy hz).le)

end ThreeProblems.KProof

