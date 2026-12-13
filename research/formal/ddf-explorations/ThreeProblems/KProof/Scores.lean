import KProof.Certificates

/-! # From polynomial certificates to inequality of normalized Kemeny scores -/

namespace ThreeProblems.KProof

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def score (a b c d : ℚ) : ℚ := scaledScore a b c d / volume a b c d

private theorem volume_drop (a b c d : ℚ) :
    volume a b (c - 1) (d + 1) = volume a b c d - (a + b + c) := by
  unfold volume
  ring

private theorem volume_add (a b c d : ℚ) :
    volume (a + 1) (b - 1) c d = volume a b c d + (a + 1) := by
  unfold volume
  ring

private theorem original_identity (a b c d : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let r := a + c + 1
    let j := a + b + c
    originalNum a b c d = 4 * (c + 1) * (r + 1) * (j + 2) * scaledScore a b c d := by
  unfold originalNum scaledScore
  dsimp only
  field_simp

private theorem drop_identity (a b c d : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let r := a + c + 1
    let j := a + b + c
    dropNum a b c d = 2 * c * (c + 1) * r * (r + 1) * (j + 1) * (j + 2) *
      (scaledScore a b (c - 1) (d + 1) - scaledScore a b c d) := by
  unfold dropNum scaledScore
  dsimp only
  rw [volume_drop, show a + (c - 1) + 1 = a + c + 1 - 1 by ring,
    show a + b + (c - 1) + 2 = a + b + c + 1 by ring]
  simp only [sub_add_cancel]
  set r := a + c + 1
  set j := a + b + c
  have hr : 0 < r := by unfold r; positivity
  have hj : 0 < j := by unfold j; positivity
  field_simp
  ring

def addNum (a b c d : ℚ) : ℚ :=
  let r := a + c + 1
  let j := a + b + c
  let u := c + 1
  let v := volume a b c d
  2 * (r + u + 2) * v * (j + 2) -
    (a + 3 * u) * (r + 1) * (r + 2) * (j + 2) -
    2 * (a + 1) * u * (r + 1) * (j + 2) +
    2 * (2 * d * c - c * u) * (r + 1) * (r + 2)

private theorem add_identity (a b c d : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let r := a + c + 1
    let j := a + b + c
    (a + 1) * addNum a b c d = 2 * (c + 1) * (r + 1) * (r + 2) * (j + 2) *
      (scaledScore (a + 1) (b - 1) c d - scaledScore a b c d) := by
  unfold addNum scaledScore
  dsimp only
  rw [volume_add, show a + 1 + c + 1 = a + c + 1 + 1 by ring,
    show a + 1 + (b - 1) + c = a + b + c by ring,
    show a + c + 1 + 1 + 1 = a + c + 1 + 2 by ring]
  set j := a + b + c
  have hj : 0 < j := by unfold j; positivity
  field_simp
  unfold volume
  ring

private theorem deletion_identity (a b c d : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let r := a + c + 1
    let j := a + b + c
    deletion a b c d = 4 * c * (c + 1) * r * (r + 1) * (j + 1) * (j + 2) *
      (volume a b c d * scaledScore a b (c - 1) (d + 1) -
        volume a b (c - 1) (d + 1) * scaledScore a b c d) := by
  unfold deletion
  dsimp only
  rw [original_identity a b c d ha hb hc, drop_identity a b c d ha hb hc, volume_drop]
  ring

private theorem combined_identity (a b c d : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let r := a + c + 1
    let j := a + b + c
    (a + 1) * combined a b c d = 2 * c * (c + 1) * r * (r + 1) * (r + 2) * (j + 1) *
      (j + 2) * ((a + 1) * (scaledScore a b (c - 1) (d + 1) - scaledScore a b c d) +
        j * (scaledScore (a + 1) (b - 1) c d - scaledScore a b c d)) := by
  dsimp only
  change (a + 1) * (((a + c + 1) + 2) * dropNum a b c d +
    (a + b + c) * c * (a + c + 1) * (a + b + c + 1) * addNum a b c d) = _
  rw [drop_identity a b c d ha hb hc]
  have h := add_identity a b c d ha hb hc
  dsimp only at h
  linear_combination ((a + b + c) * c * (a + c + 1) * (a + b + c + 1)) * h

private theorem gain_of_certificates (a b c d : ℚ) (ha : 0 < a) (hb : 0 < b)
    (hc : 1 ≤ c) (hd : 0 < d)
    (h : 0 < deletion a b c d ∨ 0 < combined a b c d) :
    score a b c d < score (a + 1) (b - 1) c d ∨
    score a b c d < score a b (c - 1) (d + 1) := by
  have hc' : 0 < c := by linarith
  have hcm : 0 ≤ c - 1 := by linarith
  have hv : 0 < volume a b c d := by unfold volume; positivity
  have hw : 0 < volume a b (c - 1) (d + 1) := by unfold volume; positivity
  have ht : 0 < volume (a + 1) (b - 1) c d := by rw [volume_add]; positivity
  unfold score
  rw [div_lt_div_iff₀ hv ht, div_lt_div_iff₀ hv hw]
  rcases h with h | h
  · right
    rw [deletion_identity a b c d ha hb hc'] at h
    have hq := pos_of_mul_pos_right h (by positivity)
    linarith only [hq]
  · have hq := mul_pos (show 0 < a + 1 by positivity) h
    rw [combined_identity a b c d ha hb hc'] at hq
    have hq' := mul_pos hv (pos_of_mul_pos_right hq (by positivity))
    rw [volume_add, volume_drop]
    by_contra! hbad
    obtain ⟨hi, hj⟩ := hbad
    have h1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ a + b + c by positivity)
    have h2 := mul_le_mul_of_nonneg_left hj (show 0 ≤ a + 1 by positivity)
    linarith only [hq', h1, h2]

private theorem exceptional_gain (d : ℚ) (hd : 4 ≤ d) :
    score 1 1 1 d < score (1 + 1) (1 - 1) 1 d := by
  have hd0 : 0 < d := by linarith
  unfold score scaledScore volume
  norm_num
  field_simp
  nlinarith

theorem gain (a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    score a b c d < score ((a : ℚ) + 1) ((b : ℚ) - 1) c d ∨
    score a b c d < score a b ((c : ℚ) - 1) ((d : ℚ) + 1) := by
  have haq : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hbq : (1 : ℚ) ≤ b := by exact_mod_cast hb
  have hcq : (1 : ℚ) ≤ c := by exact_mod_cast hc
  have hdq : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  by_cases hs : d ≤ a + c + 1
  · exact gain_of_certificates _ _ _ _ (by linarith : (0 : ℚ) < a)
      (by linarith : (0 : ℚ) < b) hcq hdq
      (.inl (deletion_pos _ _ _ _ haq hbq hcq hdq (by exact_mod_cast hs)))
  by_cases he : a + b + c = 3
  · obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 := by omega
    left
    simpa only [Nat.cast_one] using exceptional_gain d (by exact_mod_cast (by omega : 4 ≤ d))
  apply gain_of_certificates _ _ _ _ (by linarith) (by linarith) hcq hdq
  right
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
  simp only [Nat.cast_succ]
  exact combined_pos x y z _ (by omega) (by exact_mod_cast (by omega :
    x + 1 + (z + 1) + 1 ≤ d))

end ThreeProblems.KProof

