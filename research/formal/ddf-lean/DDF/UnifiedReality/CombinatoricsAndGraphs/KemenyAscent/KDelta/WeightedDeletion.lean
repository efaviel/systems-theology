import DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination

/-!
# A weighted sum of deletion gains

For a code starting with a zero and an initial run of a ones, set A = a(a+1)/2.
The last two ones are at positions i and i+z, and S is the sum of all one
positions. Consider deletions of every nonterminal one after the first gap.
Give a deletion at position x weight S-x, counted twice when x=i. At an
intermediate position j with r remaining ones (including the current bit)
and prefix sum P, the total weight multiplicity of the earlier deletions
is immaterial. Their positions sum to P-A. Later deletions have multiplicity
r-b and position sum S-P-bj-z, where b is the bit at j. This follows by
replacing the terminal position i+z with a second copy of i.

We certify the contribution of an individual step to this weighted sum.
Every step after the leading run and strictly before i contributes positively.
When all deletable ones are included, take A = 0. For z = 1 the last pair
also contributes positively. This sign argument for the last pair uses its adjacency.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def tri (j : ℚ) : ℚ := j * (j + 1) / 2

def scaled (S t b C y : ℚ) : ℚ := (t * (S - t) - b * C * S) / (C * y)

theorem step_scaled (S : ℚ) (j r P : ℕ) (b : Bool)
    (hS : 0 < S) (hj : 0 < j) (hr : 0 < r) :
    let J : ℚ := j
    let B : ℚ := if b then 1 else 0
    S * kemenyStep (2 * S) j r P b =
      scaled S (P - B * J * (J - 1) / 2) B (tri J) (r + B * J) := by
  have hj' : (0 : ℚ) < j := by exact_mod_cast hj
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  cases b <;> simp only [kemenyStep, Bool.false_eq_true, ↓reduceIte, scaled, tri,
    zero_mul, one_mul, add_zero, sub_zero] <;> field_simp <;> ring

/-- Total contribution from deletions strictly before the current step.
The sum of the deleted positions is x. -/
def earlier (S t C y x : ℚ) : ℚ := -x * (S - t) ^ 2 / (S * C * y)

/-- Total contribution from n deletions strictly after the current step.
The sum of the deleted positions is x. -/
def later (S t b C y n x : ℚ) : ℚ :=
  (n * (t * (S - t) - b * C * S) - x * (t - b * C)) / (C * y * (y - 1)) -
    x * t ^ 2 / (S * C * y)

theorem earlier_single (S t b C y x : ℚ)
    (hS : 0 < S) (hC : 0 < C) (hy : 0 < y) :
    scaled (S - x) (t - x) b C y - (S - x) / S * scaled S t b C y =
      earlier S t C y x := by
  unfold scaled earlier
  field_simp
  ring

theorem later_single (S t b C y x : ℚ)
    (hS : 0 < S) (hC : 0 < C) (hy : 1 < y) :
    scaled (S - x) t b C (y - 1) - (S - x) / S * scaled S t b C y =
      later S t b C y 1 x := by
  have hy' : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  unfold scaled later
  field_simp
  ring

theorem earlier_add (S t C y x x' : ℚ) :
    earlier S t C y x + earlier S t C y x' = earlier S t C y (x + x') := by
  unfold earlier
  ring

theorem later_add (S t b C y n n' x x' : ℚ) :
    later S t b C y n x + later S t b C y n' x' =
      later S t b C y (n + n') (x + x') := by
  unfold later
  ring

def own (S P j r : ℚ) : ℚ :=
  scaled (S - j) P 0 (tri j) (r - 1) -
    (S - j) / S * scaled S (P - j * (j - 1) / 2) 1 (tri j) (j + r)

/-- The initial run contributes a copies of this term, with R total ones
and k ones to the right of the first gap. -/
theorem initial_step (S A z R k C : ℚ) (hS : 0 < S) (hC : 0 < C) (hR : 0 < R) :
    later S 0 1 C (R + 1) k (S - A - z) =
      -((k - 1) * S + A + z) / (R * (R + 1)) := by
  unfold later
  rw [add_sub_cancel_right]
  field_simp
  ring

def zeroGain (S P A z C r : ℚ) : ℚ :=
  (z * P ^ 2 + A * (S - P) ^ 2 + S * P * z / (r - 1)) / (S * C * r)

theorem zero_step (S P A z C r : ℚ) (hS : 0 < S) (hC : 0 < C) (hr : 1 < r) :
    earlier S P C r (P - A) + later S P 0 C r r (S - P - z) =
      zeroGain S P A z C r := by
  have hr' : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  unfold earlier later zeroGain
  field_simp
  ring

theorem zero_step_pos (S P A z C r : ℚ)
    (hS : 0 < S) (hP : 0 < P) (hA : 0 ≤ A) (hz : 0 < z)
    (hC : 0 < C) (hr : 1 < r) :
    0 < zeroGain S P A z C r := by
  have hr' : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  unfold zeroGain
  positivity

def oneCore (P j r d z : ℚ) : ℚ :=
  2 * d * P / (r - 1) + P * (2 * j + r) + 2 * j * d +
    j * (r - 1) * (3 * j + 2 * r - 1) / 2 + z * (P - j ^ 2) / tri j

def oneGain (S P A z j r : ℚ) : ℚ :=
  let t := P - j * (j - 1) / 2
  let y := j + r
  let d := S - P - r * j - r * (r - 1) / 2
  (A * (S - t) ^ 2 + z * t ^ 2) / (S * tri j * y) +
    oneCore P j r d z / (y * (y - 1))

theorem one_step (S P A z j r : ℚ) (hS : 0 < S) (hj : 0 < j) (hr : 2 < r) :
    let t := P - j * (j - 1) / 2
    earlier S t (tri j) (j + r) (P - A) + own S P j r +
      later S t 1 (tri j) (j + r) (r - 1) (S - P - j - z) =
      oneGain S P A z j r := by
  have hr' : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hy1 : 0 < j + r - 1 := by linarith
  simp only [earlier, own, later, scaled, oneGain, oneCore, tri]
  field_simp
  ring

theorem one_core_pos (P j r d z : ℚ)
    (hP : 0 ≤ P) (hj : 1 ≤ j) (hr : 3 ≤ r) (hz : 1 ≤ z) (hd : z - 1 ≤ d) :
    0 < oneCore P j r d z := by
  have hj' : 0 < j := by linarith
  have hr' : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hd' : 0 ≤ d := by linarith
  have hz' : 0 < z := by linarith
  have hlow : -2 * z ≤ z * (P - j ^ 2) / tri j := by
    rw [le_div_iff₀ (by unfold tri; positivity : 0 < tri j)]
    unfold tri
    nlinarith [mul_nonneg hz'.le hP, mul_pos hz' hj']
  have hlarge : 2 < j * (r - 1) * (3 * j + 2 * r - 1) / 2 := by
    have hprod : 2 ≤ j * (r - 1) :=
      le_trans (by norm_num : (2 : ℚ) ≤ 1 * 2)
        (mul_le_mul hj (by linarith : 2 ≤ r - 1) (by norm_num) hj'.le)
    nlinarith [mul_le_mul hprod (by linarith : 8 ≤ 3 * j + 2 * r - 1)
      (by norm_num) (by positivity : 0 ≤ j * (r - 1))]
  have hpd : 0 ≤ 2 * d * P / (r - 1) := by positivity
  have hpj : 0 ≤ P * (2 * j + r) := by positivity
  unfold oneCore
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) hd']

theorem one_step_pos (S P A z j r : ℚ)
    (hS : 0 < S) (hP : 0 ≤ P) (hA : 0 ≤ A) (hj : 1 ≤ j) (hr : 3 ≤ r)
    (hz : 1 ≤ z) (hd : z - 1 ≤ S - P - r * j - r * (r - 1) / 2) :
    0 < oneGain S P A z j r := by
  have hj' : 0 < j := by linarith
  have hr' : 0 < r := by linarith
  have hz' : 0 < z := by linarith
  have hy1 : 0 < j + r - 1 := by linarith
  have hc := one_core_pos P j r _ z hP hj hr hz hd
  unfold oneGain
  dsimp only
  exact add_pos_of_nonneg_of_pos (by unfold tri; positivity) (div_pos hc (by positivity))

/-- The last two bits are adjacent ones. Include all earlier one deletions
and count the penultimate deletion twice. The terminal step of the scan
changes by minus the deleted position times (j+1)/(2S). -/
def terminalPair (S P j : ℚ) : ℚ :=
  earlier S (P - j * (j - 1) / 2) (tri j) (j + 2) P +
    2 * own S P j 2 - (P + 2 * j) * (j + 1) / (2 * S)

theorem terminal_pair_pos (S P j : ℚ)
    (hP : 0 ≤ P) (hj : 0 < j) (hsum : S = P + 2 * j + 1) :
    0 < terminalPair S P j := by
  have hS : 0 < S := by linarith
  have h :
      terminalPair S P j =
        (6 * j ^ 3 + 18 * j ^ 2 * P + 6 * j ^ 2 + 8 * j * P ^ 2 +
          22 * j * P + 8 * P ^ 2 + 4 * P) / (2 * j * (j + 2) * S) := by
    unfold terminalPair earlier own scaled tri
    field_simp
    rw [hsum]
    ring
  rw [h]
  positivity

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta


