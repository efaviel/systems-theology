import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Measurement scales and admissible transformations

A statement about measured values is meaningful for a scale when every
admissible recoding preserves its truth in both directions. We use arbitrary
labels for nominal scales and real numbers for numerical observations.

The groups act on a fixed set of labels or values. For ordinal scales this
requires a strictly increasing bijection. The order comparison theorem also
covers strictly increasing maps into a different range.

For interval scales we track the unit and the origin separately. Differences
transform with the unit alone, while a two-point arithmetic mean transforms
with both parameters. Fixing zero singles out the ratio subgroup.
-/

namespace DDF.Epistemics.MeasurementTheoryScalesAndInvariance

/-! ## Admissible transformations -/

/-- Every relabeling of the given set of categories is admissible. -/
def nominalGroup (α : Type*) : Subgroup (Equiv.Perm α) := ⊤

/-- Increasing permutations of a fixed ordered scale. -/
def ordinalGroup (α : Type*) [LinearOrder α] : Subgroup (Equiv.Perm α) where
  carrier := {p | StrictMono p}
  one_mem' := strictMono_id
  mul_mem' := fun hp hq => hp.comp hq
  inv_mem' := by
    intro p hp x y hxy
    apply hp.lt_iff_lt.mp
    simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using hxy

/-- A choice of unit and origin gives an explicit invertible recoding.
Its inverse first subtracts the origin and then divides by the unit. -/
noncomputable def affineChange (a b : ℝ) (ha : 0 < a) : Equiv.Perm ℝ where
  toFun x := a * x + b
  invFun y := (y - b) / a
  left_inv x := by
    change (a * x + b - b) / a = x
    rw [div_eq_iff ha.ne']
    ring
  right_inv y := by
    change a * ((y - b) / a) + b = y
    field_simp
    ring

/-- Interval scales allow arbitrary origins and positive changes of unit. -/
def intervalGroup : Subgroup (Equiv.Perm ℝ) where
  carrier := {p | ∃ a b : ℝ, 0 < a ∧ ∀ x, p x = a * x + b}
  one_mem' := ⟨1, 0, zero_lt_one, fun x => by simp [Equiv.Perm.one_apply]⟩
  mul_mem' := by
    rintro p q ⟨a, b, ha, hp⟩ ⟨c, d, hc, hq⟩
    refine ⟨a * c, a * d + b, mul_pos ha hc, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hp, hq]
    ring
  inv_mem' := by
    rintro p ⟨a, b, ha, hp⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_pos.mpr ha, fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hp]
    field_simp
    ring

/-- Ratio scales form the subgroup of interval recodings that fix zero. -/
def ratioGroup : Subgroup (Equiv.Perm ℝ) where
  carrier := {p | p ∈ intervalGroup ∧ p 0 = 0}
  one_mem' := ⟨intervalGroup.one_mem, rfl⟩
  mul_mem' := by
    rintro p q ⟨hp, hp₀⟩ ⟨hq, hq₀⟩
    exact ⟨intervalGroup.mul_mem hp hq, by rw [Equiv.Perm.mul_apply, hq₀, hp₀]⟩
  inv_mem' := by
    rintro p ⟨hp, hp₀⟩
    exact ⟨intervalGroup.inv_mem hp, Equiv.Perm.inv_eq_iff_eq.mpr hp₀.symm⟩

/-- The fixed-origin definition is equivalent to the usual positive-slope formula. -/
theorem mem_ratioGroup_iff {p : Equiv.Perm ℝ} :
    p ∈ ratioGroup ↔ ∃ a : ℝ, 0 < a ∧ ∀ x, p x = a * x := by
  constructor
  · rintro ⟨⟨a, b, ha, hp⟩, hp₀⟩
    have hb : b = 0 := by simpa [hp] using hp₀
    exact ⟨a, ha, fun x => by simp [hp, hb]⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨⟨a, 0, ha, fun x => by simp [hp]⟩, by simp [hp]⟩

/-- Concrete interval recodings realize every allowed parameter pair. -/
theorem affineChange_mem_interval (a b : ℝ) (ha : 0 < a) :
    affineChange a b ha ∈ intervalGroup :=
  ⟨a, b, ha, fun _ => rfl⟩

/-- Among the concrete affine recodings, precisely those with zero offset
are admissible on a ratio scale. -/
theorem affineChange_mem_ratio_iff (a b : ℝ) (ha : 0 < a) :
    affineChange a b ha ∈ ratioGroup ↔ b = 0 := by
  change (affineChange a b ha ∈ intervalGroup ∧ a * 0 + b = 0) ↔ b = 0
  simp [affineChange_mem_interval]

theorem ratio_le_interval : ratioGroup ≤ intervalGroup := fun _ hp => hp.1

theorem interval_le_ordinal : intervalGroup ≤ ordinalGroup ℝ := by
  rintro p ⟨a, b, ha, hp⟩ x y hxy
  rw [hp, hp]
  exact add_lt_add_left (mul_lt_mul_of_pos_left hxy ha) b

/-! ## Equality and order -/

/-- Both agreement and disagreement of category labels survive relabeling. -/
theorem nominal_equality {α : Type*} (p : Equiv.Perm α) (x y : α) :
    p x = p y ↔ x = y :=
  p.injective.eq_iff

/-- No inverse on the whole codomain is needed to reflect an ordinal comparison. -/
theorem ordinal_order {α β : Type*} [LinearOrder α] [Preorder β]
    {f : α → β} (hf : StrictMono f) (x y : α) : f x < f y ↔ x < y :=
  hf.lt_iff_lt

theorem interval_order {p : Equiv.Perm ℝ} (hp : p ∈ intervalGroup) (x y : ℝ) :
    p x < p y ↔ x < y :=
  ordinal_order (interval_le_ordinal hp) x y

theorem ratio_order {p : Equiv.Perm ℝ} (hp : p ∈ ratioGroup) (x y : ℝ) :
    p x < p y ↔ x < y :=
  interval_order (ratio_le_interval hp) x y

/-! ## Comparing changes and two-point means -/

/-- The arithmetic mean of two observations with equal weight. -/
noncomputable def pairMean (x y : ℝ) : ℝ := (x + y) / 2

/-- A comparison uses the same recoding for all four observations. -/
def PreservesMeanComparisons (f : ℝ → ℝ) : Prop :=
  ∀ w x y z, pairMean (f w) (f x) < pairMean (f y) (f z) ↔
    pairMean w x < pairMean y z

/-- Changes are directed differences, so this also covers decreases. -/
def PreservesDifferenceComparisons (f : ℝ → ℝ) : Prop :=
  ∀ w x y z, f w - f x < f y - f z ↔ w - x < y - z

/-- Reordering the four observations converts a comparison of changes into
a comparison of means. This equivalence puts no assumptions on the recoding. -/
theorem preservesMean_iff_preservesDifference (f : ℝ → ℝ) :
    PreservesMeanComparisons f ↔ PreservesDifferenceComparisons f := by
  have rearrange (w x y z : ℝ) :
      w - x < y - z ↔ pairMean w z < pairMean y x := by
    unfold pairMean
    constructor <;> intro h <;> linarith
  constructor
  · intro h w x y z
    rw [rearrange, rearrange]
    exact h w z y x
  · intro h w x y z
    rw [← rearrange, ← rearrange]
    exact h w z y x

/-- Changing units and origin commutes with taking an arithmetic mean. -/
theorem interval_pairMean {p : Equiv.Perm ℝ} (hp : p ∈ intervalGroup) (x y : ℝ) :
    pairMean (p x) (p y) = p (pairMean x y) := by
  obtain ⟨a, b, _, h⟩ := hp
  simp only [h, pairMean]
  ring

/-- Interval recodings preserve the truth of every two-point mean comparison. -/
theorem interval_mean_comparisons {p : Equiv.Perm ℝ} (hp : p ∈ intervalGroup) :
    PreservesMeanComparisons p := by
  intro w x y z
  rw [interval_pairMean hp, interval_pairMean hp]
  exact interval_order hp _ _

theorem interval_difference_comparisons {p : Equiv.Perm ℝ} (hp : p ∈ intervalGroup) :
    PreservesDifferenceComparisons p :=
  (preservesMean_iff_preservesDifference p).mp (interval_mean_comparisons hp)

/-- Both four-observation comparisons descend to the subgroup of positive scalings. -/
theorem ratio_mean_and_difference_comparisons {p : Equiv.Perm ℝ} (hp : p ∈ ratioGroup) :
    PreservesMeanComparisons p ∧ PreservesDifferenceComparisons p :=
  ⟨interval_mean_comparisons (ratio_le_interval hp),
   interval_difference_comparisons (ratio_le_interval hp)⟩

/-! ## Ratios and the choice of origin -/

/-- A positive scaling cancels from a quotient, so every assertion of a
specified ratio has the same truth value after recoding. This identity also
holds at zero under the field convention for division. -/
theorem ratio_statement {p : Equiv.Perm ℝ} (hp : p ∈ ratioGroup) (x y c : ℝ) :
    p x / p y = c ↔ x / y = c := by
  obtain ⟨a, ha, h⟩ := mem_ratioGroup_iff.mp hp
  rw [h, h, mul_div_mul_left x y ha.ne']

/-- The ratio of two changes is meaningful even with a free origin. -/
theorem interval_ratio_of_differences {p : Equiv.Perm ℝ} (hp : p ∈ intervalGroup)
    (w x y z : ℝ) : (p w - p x) / (p y - p z) = (w - x) / (y - z) := by
  obtain ⟨a, b, ha, h⟩ := hp
  have diff (u v : ℝ) : p u - p v = a * (u - v) := by rw [h, h]; ring
  rw [diff, diff, mul_div_mul_left _ _ ha.ne']

/-- For distinct observations with defined quotients, preserving even this
one raw ratio characterizes the origin-fixing subgroup among interval maps. -/
theorem interval_preserves_ratio_iff {p : Equiv.Perm ℝ} (hp : p ∈ intervalGroup)
    {x y : ℝ} (hxy : x ≠ y) (hy : y ≠ 0) (hpy : p y ≠ 0) :
    p x / p y = x / y ↔ p ∈ ratioGroup := by
  constructor
  · intro heq
    obtain ⟨a, b, ha, h⟩ := hp
    have cross := (div_eq_div_iff hpy hy).mp heq
    rw [h, h] at cross
    have vanish : b * (x - y) = 0 := by linarith only [cross]
    have hb := (mul_eq_zero.mp vanish).resolve_right (sub_ne_zero.mpr hxy)
    exact ⟨⟨a, b, ha, h⟩, by simp [h, hb]⟩
  · intro hr
    exact (ratio_statement hr x y (x / y)).mpr rfl

/-! ## Counterexamples and strict inclusions -/

/-- A change of ordinal coordinates that leaves nonpositive values fixed
and multiplies positive values by four. The inverse divides that side by four. -/
noncomputable def bentScale : Equiv.Perm ℝ where
  toFun x := if x ≤ 0 then x else 4 * x
  invFun y := if y ≤ 0 then y else y / 4
  left_inv x := by
    by_cases hx : x ≤ 0
    · simp [hx]
    · have hpos : ¬ 4 * x ≤ 0 := by linarith
      simp [hx, hpos]
  right_inv y := by
    by_cases hy : y ≤ 0
    · simp [hy]
    · have hpos : ¬ y / 4 ≤ 0 := by linarith
      simp only [hy, hpos, ite_false]
      ring

theorem bentScale_mem_ordinal : bentScale ∈ ordinalGroup ℝ := by
  intro x y hxy
  change (if x ≤ 0 then x else 4 * x) < (if y ≤ 0 then y else 4 * y)
  split_ifs <;> linarith

/-- The means of (-4, 2) and (-1, 0) start at -1 and -1/2.
After recoding they are 2 and -1/2, giving a strict reversal. -/
theorem ordinal_mean_reversal :
    pairMean (-4) 2 < pairMean (-1) 0 ∧
    pairMean (bentScale (-1)) (bentScale 0) <
      pairMean (bentScale (-4)) (bentScale 2) := by
  norm_num [pairMean, bentScale]

/-- The corresponding differences start at 2 and 3 and become 8 and 3. -/
theorem ordinal_difference_reversal :
    (2 : ℝ) - 0 < -1 - (-4) ∧
    bentScale (-1) - bentScale (-4) < bentScale 2 - bentScale 0 := by
  norm_num [bentScale]

/-- A single increasing bijection defeats both proposed invariances. -/
theorem ordinal_counterexample :
    ∃ p ∈ ordinalGroup ℝ, ¬ PreservesMeanComparisons p ∧
      ¬ PreservesDifferenceComparisons p := by
  have hmean : ¬ PreservesMeanComparisons bentScale := by
    intro h
    exact (not_lt_of_gt ordinal_mean_reversal.2)
      ((h (-4) 2 (-1) 0).mpr ordinal_mean_reversal.1)
  exact ⟨bentScale, bentScale_mem_ordinal, hmean,
    fun h => hmean ((preservesMean_iff_preservesDifference bentScale).mpr h)⟩

/-- For each nonzero shift b, the observations 2b and b have ratio 2.
Translation by b turns this into the ratio of 3b to 2b, namely 3/2.
Both denominators are nonzero for the entire family. -/
theorem shift_ratio_counterexample (b : ℝ) (hb : b ≠ 0) :
    (2 * b) / b = 2 ∧
    affineChange 1 b zero_lt_one (2 * b) / affineChange 1 b zero_lt_one b = 3 / 2 := by
  change (2 * b) / b = 2 ∧ (1 * (2 * b) + b) / (1 * b + b) = 3 / 2
  have hden : 1 * b + b ≠ 0 := by
    intro h
    apply hb
    linarith
  constructor
  · exact (div_eq_iff hb).mpr rfl
  · rw [div_eq_div_iff hden (by norm_num : (2 : ℝ) ≠ 0)]
    ring

/-- On positive observations alone, the unit translation already refutes
invariance of the statement that one value is twice another. -/
theorem interval_ratio_reversal :
    ∃ p ∈ intervalGroup, (2 : ℝ) / 1 = 2 ∧ p 2 / p 1 ≠ 2 := by
  refine ⟨affineChange 1 1 zero_lt_one, affineChange_mem_interval .., by norm_num, ?_⟩
  norm_num [affineChange]

/-- The translation, the bent scale, and negation separate the three adjacent
subgroups. All strict inclusions refer to transformations of the same real line. -/
theorem strict_scale_hierarchy :
    ratioGroup < intervalGroup ∧ intervalGroup < ordinalGroup ℝ ∧
      ordinalGroup ℝ < nominalGroup ℝ := by
  refine ⟨lt_of_le_not_ge ratio_le_interval ?_,
    lt_of_le_not_ge interval_le_ordinal ?_, lt_of_le_not_ge le_top ?_⟩
  · intro h
    have hz := (affineChange_mem_ratio_iff 1 1 zero_lt_one).mp
      (h (affineChange_mem_interval 1 1 zero_lt_one))
    norm_num at hz
  · obtain ⟨p, hp, hmean, _⟩ := ordinal_counterexample
    exact fun h => hmean (interval_mean_comparisons (h hp))
  · intro h
    have hn : StrictMono (Equiv.neg ℝ) :=
      h (show Equiv.neg ℝ ∈ nominalGroup ℝ from Set.mem_univ _)
    have hlt := hn (show (0 : ℝ) < 1 by norm_num)
    change -(0 : ℝ) < -1 at hlt
    norm_num at hlt

end DDF.Epistemics.MeasurementTheoryScalesAndInvariance
