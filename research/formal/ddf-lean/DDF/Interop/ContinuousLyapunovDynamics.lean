import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Reality.DisputeResolutionEngine
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gradient flow and folds of the quartic Landau potential

At fixed field the energy dissipates at exactly the square of the slope.
The stationary cubic has three, two, or one distinct real zeros according
to the sign of its discriminant. At the fold the lost minimum meets the
intervening maximum. An exact energy difference identifies the surviving
global minimum without solving the cubic by radicals.
-/

namespace DDF.Interop.ContinuousLyapunovDynamics

open DDF.Foundations.DynamicalSystemsAndControl
open Filter Set
open scoped Topology

noncomputable section

export DDF.Foundations.DynamicalSystemsAndControl (V)

/-- The slope of the potential at fixed field. -/
def V' (h x : ℝ) : ℝ := x ^ 3 - x - h

/-- The field-independent curvature. -/
def V'' (_h x : ℝ) : ℝ := 3 * x ^ 2 - 1

theorem potential_formula (h x : ℝ) :
    V h x = x ^ 4 / 4 - x ^ 2 / 2 - h * x := by
  unfold V freeEnergy
  ring

theorem potential_hasDerivAt (h x : ℝ) : HasDerivAt (V h) (V' h x) x :=
  hasDerivAt_V h x

theorem deriv_potential (h : ℝ) : deriv (V h) = V' h :=
  funext fun x => (potential_hasDerivAt h x).deriv

theorem slope_hasDerivAt (h x : ℝ) : HasDerivAt (V' h) (V'' h x) x := by
  rw [← deriv_potential]
  exact landau_curvature h x

theorem second_derivative (h x : ℝ) : deriv (deriv (V h)) x = V'' h x :=
  (landau_curvature h x).deriv

/-- Unit-mobility gradient flow, with time ranging over the whole real line. -/
abbrev GradientFlow (h : ℝ) (x : ℝ → ℝ) : Prop :=
  IsIntegralCurve x (fun _ y => -V' h y)

theorem energy_hasDerivAt {h : ℝ} {x : ℝ → ℝ} (hx : GradientFlow h x) (t : ℝ) :
    HasDerivAt (fun s => V h (x s)) (-(V' h (x t)) ^ 2) t := by
  apply ((potential_hasDerivAt h (x t)).comp t (hx t)).congr_deriv
  ring

theorem energy_deriv_nonpos {h : ℝ} {x : ℝ → ℝ} (hx : GradientFlow h x) (t : ℝ) :
    deriv (fun s => V h (x s)) t ≤ 0 := by
  rw [(energy_hasDerivAt hx t).deriv]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- The mean value theorem turns pointwise dissipation into a two-time inequality. -/
theorem energy_antitone {h : ℝ} {x : ℝ → ℝ} (hx : GradientFlow h x) :
    Antitone (fun t => V h (x t)) :=
  antitone_of_deriv_nonpos (fun t => (energy_hasDerivAt hx t).differentiableAt)
    (energy_deriv_nonpos hx)

theorem energy_deriv_eq_zero_iff {h : ℝ} {x : ℝ → ℝ} (hx : GradientFlow h x) (t : ℝ) :
    deriv (fun s => V h (x s)) t = 0 ↔ V' h (x t) = 0 := by
  rw [(energy_hasDerivAt hx t).deriv, neg_eq_zero, sq_eq_zero_iff]

theorem stationary_flow_iff (h a : ℝ) :
    GradientFlow h (fun _ => a) ↔ V' h a = 0 := by
  constructor
  · intro hx
    have he := (hx 0).unique (hasDerivAt_const (0 : ℝ) a)
    exact neg_eq_zero.mp he
  · intro ha t
    simpa only [ha, neg_zero] using hasDerivAt_const t a

/-! ## Energy comparisons at a stationary point -/

/-- The exact fourth-order expansion after the linear term has vanished. -/
theorem stationary_energy_gap {h a : ℝ} (ha : V' h a = 0) (y : ℝ) :
    V h y - V h a = (y - a) ^ 2 * ((y + a) ^ 2 + 2 * (a ^ 2 - 1)) / 4 := by
  change a ^ 3 - a - h = 0 at ha
  rw [potential_formula, potential_formula, ← sub_eq_zero.mp ha]
  ring

/-- The sign of the quadratic factor near the root is the sign of the curvature. -/
private theorem local_energy_factor (a : ℝ) :
    Tendsto (fun y : ℝ => (y + a) ^ 2 + 2 * (a ^ 2 - 1)) (𝓝 a)
      (𝓝 (2 * (3 * a ^ 2 - 1))) := by
  have hc : Continuous (fun y : ℝ => (y + a) ^ 2 + 2 * (a ^ 2 - 1)) :=
    ((continuous_id.add continuous_const).pow 2).add continuous_const
  rw [show 2 * (3 * a ^ 2 - 1) = (a + a) ^ 2 + 2 * (a ^ 2 - 1) by ring]
  exact hc.continuousAt

theorem strict_local_min_of_curvature {h a : ℝ} (ha : V' h a = 0) (hc : 0 < V'' h a) :
    ∀ᶠ y in 𝓝 a, y ≠ a → V h a < V h y := by
  have hp : 0 < 2 * (3 * a ^ 2 - 1) := mul_pos (by norm_num) hc
  filter_upwards [(local_energy_factor a).eventually_const_lt hp] with y hy hne
  apply sub_pos.mp
  rw [stationary_energy_gap ha]
  exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hy) (by norm_num)

theorem strict_local_max_of_curvature {h a : ℝ} (ha : V' h a = 0) (hc : V'' h a < 0) :
    ∀ᶠ y in 𝓝 a, y ≠ a → V h y < V h a := by
  have hn : 2 * (3 * a ^ 2 - 1) < 0 := mul_neg_of_pos_of_neg (by norm_num) hc
  filter_upwards [(local_energy_factor a).eventually_lt_const hn] with y hy hne
  apply sub_neg.mp
  rw [stationary_energy_gap ha]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hy) (by norm_num)

private theorem localMin_of_curvature {h a : ℝ} (ha : V' h a = 0) (hc : 0 < V'' h a) :
    IsLocalMin (V h) a := by
  filter_upwards [strict_local_min_of_curvature ha hc] with y hy
  rcases eq_or_ne y a with rfl | hne
  · exact le_rfl
  · exact (hy hne).le

private theorem localMax_of_curvature {h a : ℝ} (ha : V' h a = 0) (hc : V'' h a < 0) :
    IsLocalMax (V h) a := by
  filter_upwards [strict_local_max_of_curvature ha hc] with y hy
  rcases eq_or_ne y a with rfl | hne
  · exact le_rfl
  · exact (hy hne).le

theorem zero_field_landscape :
    V 0 (-1) = -1 / 4 ∧ V 0 1 = -1 / 4 ∧
    (∀ x, IsMinOn (V 0) univ x ↔ x = -1 ∨ x = 1) ∧
    IsLocalMax (V 0) 0 ∧ V'' 0 0 = -1 ∧ V'' 0 0 < 0 := by
  exact ⟨zero_field_global_minima.1, zero_field_global_minima.2.1, zero_field_minimizer_iff,
    localMax_of_curvature (by norm_num [V']) (by norm_num [V'']),
    by norm_num [V''], by norm_num [V'']⟩

/-- Outside the zero-field wells the quadratic factor is positive at every comparison point. -/
theorem strict_global_min_of_one_lt_sq {h a : ℝ} (ha : V' h a = 0) (hs : 1 < a ^ 2)
    {y : ℝ} (hy : y ≠ a) : V h a < V h y := by
  apply sub_pos.mp
  rw [stationary_energy_gap ha]
  exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
    (by linarith [sq_nonneg (y + a)])) (by norm_num)

/-! ## Geometry of the stationary cubic -/

/-- The positive turning point of the cubic. -/
def foldRadius : ℝ := 1 / Real.sqrt 3

/-- The magnitude of the field at either fold. -/
def foldField : ℝ := 2 * foldRadius / 3

theorem foldField_formula : foldField = 2 / (3 * Real.sqrt 3) := by
  unfold foldField foldRadius
  ring

theorem foldRadius_pos : 0 < foldRadius := by unfold foldRadius; positivity

theorem foldRadius_sq : foldRadius ^ 2 = 1 / 3 := by
  rw [foldRadius, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

theorem foldRadius_lt_one : foldRadius < 1 := by
  apply (sq_lt_sq₀ foldRadius_pos.le zero_le_one).mp
  norm_num [foldRadius_sq]

theorem foldField_pos : 0 < foldField := by
  unfold foldField
  exact div_pos (mul_pos (by norm_num) foldRadius_pos) (by norm_num)

theorem foldField_sq : 27 * foldField ^ 2 = 4 := by
  unfold foldField
  rw [div_pow, mul_pow, foldRadius_sq]
  norm_num

theorem supercritical_iff (h : ℝ) : 4 < 27 * h ^ 2 ↔ foldField < |h| := by
  rw [← sq_lt_sq₀ foldField_pos.le (abs_nonneg h), sq_abs]
  constructor <;> intro hh <;> linarith only [hh, foldField_sq]

theorem subcritical_iff (h : ℝ) : 27 * h ^ 2 < 4 ↔ |h| < foldField := by
  rw [← sq_lt_sq₀ (abs_nonneg h) foldField_pos.le, sq_abs]
  constructor <;> intro hh <;> linarith only [hh, foldField_sq]

theorem slope_reflect (h x : ℝ) : V' (-h) (-x) = -V' h x := by
  unfold V'
  ring

private theorem stationary_of_min {h a : ℝ} (ha : IsMinOn (V h) univ a) : V' h a = 0 := by
  rw [← deriv_potential]
  exact (ha.isLocalMin univ_mem).deriv_eq_zero

/-- At a root the field discriminant becomes a product depending only on its location. -/
theorem discriminant_at_root {h a : ℝ} (ha : V' h a = 0) :
    27 * h ^ 2 - 4 = (3 * a ^ 2 - 1) ^ 2 * (3 * a ^ 2 - 4) := by
  change a ^ 3 - a - h = 0 at ha
  rw [← sub_eq_zero.mp ha]
  ring

private theorem slope_factor {h a : ℝ} (ha : V' h a = 0) (y : ℝ) :
    V' h y = (y - a) * (y ^ 2 + a * y + a ^ 2 - 1) := by
  unfold V' at *
  rw [← sub_eq_zero.mp ha]
  ring

/-- Between distinct stationary points the energy gap depends only on their endpoints. -/
theorem energy_gap_between_roots {h a b : ℝ} (ha : V' h a = 0) (hb : V' h b = 0)
    (hne : b ≠ a) : V h b - V h a = (b - a) ^ 3 * (-(a + b)) / 4 := by
  have hq := (mul_eq_zero.mp ((slope_factor ha b).symm.trans hb)).resolve_left
    (sub_ne_zero.mpr hne)
  rw [stationary_energy_gap ha]
  linear_combination ((b - a) ^ 2 / 2) * hq

/-- Beyond either fold the unique root is also the unique global minimizer. -/
theorem supercritical_landscape {h : ℝ} (hh : 4 < 27 * h ^ 2) :
    ∃ a, V' h a = 0 ∧ (∀ y, V' h y = 0 ↔ y = a) ∧
      4 < 3 * a ^ 2 ∧ ∀ y ≠ a, V h a < V h y := by
  obtain ⟨a, hm⟩ := exists_isMinOn_V h
  have ha := stationary_of_min hm
  have hd : 0 < (3 * a ^ 2 - 1) ^ 2 * (3 * a ^ 2 - 4) := by
    rw [← discriminant_at_root ha]
    linarith
  have hr := pos_of_mul_pos_right hd (sq_nonneg _)
  refine ⟨a, ha, fun y => ⟨fun hy => ?_, fun he => he ▸ ha⟩, by linarith,
    fun _ hy => strict_global_min_of_one_lt_sq ha (by linarith) hy⟩
  have hq : 0 < y ^ 2 + a * y + a ^ 2 - 1 := by
    nlinarith only [hr, sq_nonneg (2 * y + a)]
  rw [slope_factor ha, mul_eq_zero] at hy
  exact sub_eq_zero.mp (hy.resolve_right hq.ne')

theorem unique_root_of_supercritical {h : ℝ} (hh : 4 < 27 * h ^ 2) :
    ∃! x : ℝ, x ^ 3 - x - h = 0 := by
  obtain ⟨a, ha, roots, _⟩ := supercritical_landscape hh
  exact ⟨a, ha, fun y hy => (roots y).mp hy⟩

theorem supercritical_local_min_iff_global {h x : ℝ} (hh : 4 < 27 * h ^ 2) :
    IsLocalMin (V h) x ↔ IsMinOn (V h) univ x := by
  refine ⟨fun hx => ?_, fun hx => hx.isLocalMin univ_mem⟩
  obtain ⟨a, _, roots, _, hglobal⟩ := supercritical_landscape hh
  have hx' := hx.deriv_eq_zero
  rw [deriv_potential] at hx'
  obtain rfl := (roots x).mp hx'
  exact isMinOn_univ_iff.mpr fun y => (eq_or_ne y x).elim (fun he => he ▸ le_rfl)
    (fun hne => (hglobal y hne).le)

/-- At either critical field the stationary cubic splits into a double and a simple factor. -/
theorem fold_factorizations (x : ℝ) :
    V' foldField x = (x + foldRadius) ^ 2 * (x - 2 * foldRadius) ∧
    V' (-foldField) x = (x - foldRadius) ^ 2 * (x + 2 * foldRadius) := by
  unfold V' foldField
  constructor
  · linear_combination (3 * x + 2 * foldRadius) * foldRadius_sq
  · linear_combination (3 * x - 2 * foldRadius) * foldRadius_sq

theorem fold_roots (x : ℝ) :
    (V' foldField x = 0 ↔ x = -foldRadius ∨ x = 2 * foldRadius) ∧
    (V' (-foldField) x = 0 ↔ x = foldRadius ∨ x = -(2 * foldRadius)) := by
  rw [(fold_factorizations x).1, (fold_factorizations x).2]
  simp [add_eq_zero_iff_eq_neg, sub_eq_zero]

theorem fold_curvatures :
    V'' foldField (-foldRadius) = 0 ∧ V'' foldField (2 * foldRadius) = 3 ∧
    V'' (-foldField) foldRadius = 0 ∧ V'' (-foldField) (-(2 * foldRadius)) = 3 := by
  norm_num [V'', mul_pow, foldRadius_sq]

/-- The energy crosses the horizontal tangent at the positive fold, at arbitrarily small scales. -/
theorem energy_crosses_fold {d : ℝ} (hd : 0 < d) (hdq : d < foldRadius) :
    V foldField (-foldRadius + d) < V foldField (-foldRadius) ∧
    V foldField (-foldRadius) < V foldField (-foldRadius - d) := by
  have expand (s : ℝ) : V foldField (-foldRadius + s) - V foldField (-foldRadius) =
      s ^ 3 * (s - 4 * foldRadius) / 4 := by
    rw [stationary_energy_gap ((fold_roots _).1.mpr (Or.inl rfl))]
    linear_combination (3 * s ^ 2 / 2) * foldRadius_sq
  constructor
  · apply sub_neg.mp
    rw [expand]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (pow_pos hd _) (by linarith [foldRadius_pos])) (by norm_num)
  · apply sub_pos.mp
    rw [sub_eq_add_neg (-foldRadius) d, expand]
    have hp : (-d) ^ 3 < 0 := by nlinarith only [pow_pos hd 3]
    exact div_pos (mul_pos_of_neg_of_neg hp (by linarith [foldRadius_pos])) (by norm_num)

/-! ## The three stationary points below the positive fold -/

private theorem slope_at_negative_turn (h : ℝ) : V' h (-foldRadius) = foldField - h := by
  unfold V' foldField
  linear_combination -foldRadius * foldRadius_sq

private theorem two_negative_roots {h : ℝ} (hp : 0 < h) (hs : 27 * h ^ 2 < 4) :
    ∃ a ∈ Ioo (-1) (-foldRadius), ∃ b ∈ Ioo (-foldRadius) 0, V' h a = 0 ∧ V' h b = 0 := by
  have htop : 0 < V' h (-foldRadius) := by
    rw [slope_at_negative_turn]
    exact sub_pos.mpr (by simpa [abs_of_pos hp] using (subcritical_iff h).mp hs)
  have hleft : V' h (-1) < 0 := by norm_num [V']; exact hp
  have hzero : V' h 0 < 0 := by simpa [V'] using hp
  have hcont : Continuous (V' h) :=
    continuous_iff_continuousAt.mpr fun x => (slope_hasDerivAt h x).continuousAt
  obtain ⟨a, ha, ea⟩ := intermediate_value_Ioo (neg_le_neg foldRadius_lt_one.le)
    hcont.continuousOn (show (0 : ℝ) ∈ Ioo (V' h (-1)) (V' h (-foldRadius)) from ⟨hleft, htop⟩)
  obtain ⟨b, hb, eb⟩ := intermediate_value_Ioo' (neg_nonpos.mpr foldRadius_pos.le)
    hcont.continuousOn (show (0 : ℝ) ∈ Ioo (V' h 0) (V' h (-foldRadius)) from ⟨hzero, htop⟩)
  exact ⟨a, ha, b, hb, ea, eb⟩

private theorem positive_well {h : ℝ} (hp : 0 < h) :
    ∃ c, 1 < c ∧ V' h c = 0 := by
  obtain ⟨c, hm⟩ := exists_isMinOn_V h
  have hc := pos_of_isMinOn_V hp hm
  have root := stationary_of_min hm
  have hprod : 0 < c * (c ^ 2 - 1) := by
    change c ^ 3 - c - h = 0 at root
    nlinarith only [root, hp]
  have hsq : 1 < c ^ 2 := sub_pos.mp (pos_of_mul_pos_right hprod hc.le)
  exact ⟨c, (sq_lt_sq₀ zero_le_one hc.le).mp (by simpa using hsq), root⟩

private theorem roots_exhaust {h a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : V' h a = 0) (hb : V' h b = 0) (hc : V' h c = 0) (x : ℝ) :
    V' h x = 0 ↔ x = a ∨ x = b ∨ x = c := by
  have qb := (mul_eq_zero.mp ((slope_factor ha b).symm.trans hb)).resolve_left
    (sub_ne_zero.mpr hab.ne')
  have factor (y : ℝ) : V' h y = (y - a) * (y - b) * (y + b + a) := by
    rw [slope_factor ha]
    linear_combination (y - a) * qb
  have hz := mul_eq_zero.mp ((factor c).symm.trans hc)
  have hsum := hz.resolve_left (mul_ne_zero (sub_ne_zero.mpr (hab.trans hbc).ne')
    (sub_ne_zero.mpr hbc.ne'))
  rw [factor, show x + b + a = x - c by linarith only [hsum]]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

/-- Ordered witnesses of the metastable well, barrier, and globally favored well. -/
structure CoexistingWells (h a b c : ℝ) : Prop where
  left_mem : a ∈ Ioo (-1) (-foldRadius)
  barrier_mem : b ∈ Ioo (-foldRadius) 0
  right_gt : 1 < c
  roots : ∀ x, V' h x = 0 ↔ x = a ∨ x = b ∨ x = c
  curvatures : 0 < V'' h a ∧ V'' h b < 0 ∧ 0 < V'' h c
  metastable : IsLocalMin (V h) a
  barrier : IsLocalMax (V h) b
  global_min : ∀ y ≠ c, V h c < V h y
  depth : V h c < V h a
  barrier_height : V h a < V h b

private theorem coexistingWells_of_roots {h a b c : ℝ} (ha : a ∈ Ioo (-1) (-foldRadius))
    (hb : b ∈ Ioo (-foldRadius) 0) (hc : 1 < c)
    (ra : V' h a = 0) (rb : V' h b = 0) (rc : V' h c = 0) : CoexistingWells h a b c := by
  have abr : foldRadius < -a := by linarith only [ha.2]
  have bbr : -b < foldRadius := by linarith only [hb.1]
  have ca : 0 < V'' h a := by
    have := (sq_lt_sq₀ foldRadius_pos.le (foldRadius_pos.trans abr).le).mpr abr
    unfold V''
    nlinarith only [this, foldRadius_sq]
  have cb : V'' h b < 0 := by
    have := (sq_lt_sq₀ (neg_nonneg.mpr hb.2.le) foldRadius_pos.le).mpr bbr
    unfold V''
    nlinarith only [this, foldRadius_sq]
  have hsq : 1 < c ^ 2 := by simpa using (sq_lt_sq₀ zero_le_one (zero_lt_one.trans hc).le).mpr hc
  have cc : 0 < V'' h c := by unfold V''; linarith
  have hglobal (y : ℝ) (hy : y ≠ c) := strict_global_min_of_one_lt_sq rc hsq hy
  have hab := ha.2.trans hb.1
  have hbc := hb.2.trans (zero_lt_one.trans hc)
  refine ⟨ha, hb, hc, roots_exhaust hab hbc ra rb rc, ⟨ca, cb, cc⟩,
    localMin_of_curvature ra ca, localMax_of_curvature rb cb, hglobal,
    hglobal a (hab.trans hbc).ne, sub_pos.mp ?_⟩
  rw [energy_gap_between_roots ra rb hab.ne']
  exact div_pos (mul_pos (pow_pos (sub_pos.mpr hab) _) (by linarith only [hab, hb.2])) (by norm_num)

theorem subcritical_coexistence {h : ℝ} (hp : 0 < h) (hs : 27 * h ^ 2 < 4) :
    ∃ a b c, CoexistingWells h a b c := by
  obtain ⟨a, ha, b, hb, ra, rb⟩ := two_negative_roots hp hs
  obtain ⟨c, hc, rc⟩ := positive_well hp
  exact ⟨a, b, c, coexistingWells_of_roots ha hb hc ra rb rc⟩

/-- Reflection gives the ordered three-root classification for both signs of the field. -/
theorem three_roots_of_subcritical {h : ℝ} (hs : 27 * h ^ 2 < 4) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ ∀ x, V' h x = 0 ↔ x = a ∨ x = b ∨ x = c := by
  rcases lt_trichotomy h 0 with hn | rfl | hp
  · obtain ⟨a, b, c, w⟩ := subcritical_coexistence (neg_pos.mpr hn) (by simpa using hs)
    have hab := w.left_mem.2.trans w.barrier_mem.1
    have hbc := w.barrier_mem.2.trans (zero_lt_one.trans w.right_gt)
    refine ⟨-c, -b, -a, neg_lt_neg hbc, neg_lt_neg hab, fun x => ?_⟩
    have reflected : V' h x = 0 ↔ V' (-h) (-x) = 0 := by rw [slope_reflect, neg_eq_zero]
    rw [reflected, w.roots]
    simp only [neg_eq_iff_eq_neg]
    tauto
  · refine ⟨-1, 0, 1, by norm_num, by norm_num, fun x => ?_⟩
    rw [← deriv_potential]
    exact critical_zero_field_iff x
  · obtain ⟨a, b, c, w⟩ := subcritical_coexistence hp hs
    exact ⟨a, b, c, w.left_mem.2.trans w.barrier_mem.1,
      w.barrier_mem.2.trans (zero_lt_one.trans w.right_gt), w.roots⟩

theorem two_roots_at_threshold {h : ℝ} (he : 27 * h ^ 2 = 4) :
    ∃ a b : ℝ, a < b ∧ ∀ x, V' h x = 0 ↔ x = a ∨ x = b := by
  have hs : h ^ 2 = foldField ^ 2 := by linarith only [he, foldField_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with rfl | rfl
  · exact ⟨-foldRadius, 2 * foldRadius, by linarith [foldRadius_pos], fun x => (fold_roots x).1⟩
  · exact ⟨-(2 * foldRadius), foldRadius, by linarith [foldRadius_pos],
      fun x => (fold_roots x).2.trans or_comm⟩

/-- Equality belongs to the two-root regime, making the strict threshold necessary. -/
theorem unique_root_iff (h : ℝ) : (∃! x, V' h x = 0) ↔ 4 < 27 * h ^ 2 := by
  refine ⟨fun hu => ?_, unique_root_of_supercritical⟩
  by_contra! hle
  rcases hle.lt_or_eq with hlt | he
  · obtain ⟨a, b, c, hab, _, roots⟩ := three_roots_of_subcritical hlt
    exact hab.ne (hu.unique ((roots a).2 (Or.inl rfl)) ((roots b).2 (Or.inr (Or.inl rfl))))
  · obtain ⟨a, b, hab, roots⟩ := two_roots_at_threshold he
    exact hab.ne (hu.unique ((roots a).2 (Or.inl rfl)) ((roots b).2 (Or.inr rfl)))

/-- In the shared model interface, the discriminant exactly characterizes uniqueness.
Fields six and zero witness the two sides of the criterion. -/
theorem uniqueness_exact_hinge :
    DDF.Reality.DisputeResolutionEngine.ExactHinge (fun _ : ℝ => True)
      (fun h => ∃! x, V' h x = 0) (fun h => 4 < 27 * h ^ 2) := by
  apply DDF.Reality.DisputeResolutionEngine.exactHinge_iff.mpr
  refine ⟨⟨⟨6, trivial, (unique_root_iff 6).2 (by norm_num)⟩,
    ⟨0, trivial, ?_⟩⟩, fun h _ => (unique_root_iff h).symm⟩
  change ¬ ∃! x, V' 0 x = 0
  rw [unique_root_iff]
  norm_num

/-! ## Explicit gradient trajectories -/

/-- A subcritical field for which both minima and the barrier are rational. -/
theorem rational_coexistence : CoexistingWells (120 / 343) (-5 / 7) (-3 / 7) (8 / 7) := by
  have leftBound : foldRadius < 5 / 7 := (sq_lt_sq₀ foldRadius_pos.le (by norm_num)).mp
    (by norm_num [foldRadius_sq])
  have rightBound : 3 / 7 < foldRadius := (sq_lt_sq₀ (by norm_num) foldRadius_pos.le).mp
    (by norm_num [foldRadius_sq])
  exact coexistingWells_of_roots ⟨by norm_num, by linarith⟩ ⟨by linarith, by norm_num⟩
    (by norm_num) (by norm_num [V']) (by norm_num [V']) (by norm_num [V'])

/-- A rational metastable equilibrium is a stationary flow above the ground energy. -/
theorem metastable_stationary_example :
    GradientFlow (21 / 64) (fun _ => -3 / 4) ∧ IsLocalMin (V (21 / 64)) (-3 / 4) ∧
    V (21 / 64) (3 / 4) < V (21 / 64) (-3 / 4) ∧
    ¬ StrictAnti (fun _ : ℝ => V (21 / 64) (-3 / 4)) := by
  have ha : V' (21 / 64) (-3 / 4) = 0 := by norm_num [V']
  refine ⟨(stationary_flow_iff _ _).2 ha, localMin_of_curvature ha (by norm_num [V'']),
    by norm_num [potential_formula], fun hs => ?_⟩
  exact (lt_irrefl _) (hs (show (0 : ℝ) < 1 by norm_num))

/-- A zero-field orbit from the unstable equilibrium to the positive well. -/
def escapeOrbit (t : ℝ) : ℝ := (Real.sqrt (1 + decay 1 2 t))⁻¹

theorem escapeOrbit_mem (t : ℝ) : escapeOrbit t ∈ Ioo 0 1 := by
  have hd := decay_pos (by norm_num : (0 : ℝ) < 1) 2 t
  have hs : 1 < Real.sqrt (1 + decay 1 2 t) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + decay 1 2 t) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  exact ⟨inv_pos.mpr (zero_lt_one.trans hs), inv_lt_one_of_one_lt₀ hs⟩

theorem escapeOrbit_flow : GradientFlow 0 escapeOrbit := by
  intro t
  let z := Real.sqrt (1 + decay 1 2 t)
  have hd := decay_pos (by norm_num : (0 : ℝ) < 1) 2 t
  have hu : 0 < 1 + decay 1 2 t := by linarith
  have hz : 0 < z := Real.sqrt_pos.2 hu
  have hsq : z ^ 2 = 1 + decay 1 2 t := Real.sq_sqrt hu.le
  apply ((((hasDerivAt_decay 1 2 t).const_add 1).sqrt hu.ne').inv hz.ne').congr_deriv
  change -(-2 * decay 1 2 t / (2 * z)) / z ^ 2 = -(z⁻¹ ^ 3 - z⁻¹ - 0)
  rw [show decay 1 2 t = z ^ 2 - 1 by linarith only [hsq]]
  field_simp
  ring

theorem escapeOrbit_energy_strictAnti : StrictAnti (fun t => V 0 (escapeOrbit t)) := by
  apply strictAnti_of_deriv_neg
  intro t
  rw [(energy_hasDerivAt escapeOrbit_flow t).deriv]
  apply neg_lt_zero.mpr ∘ sq_pos_of_ne_zero
  obtain ⟨hp, hl⟩ := escapeOrbit_mem t
  have hs : escapeOrbit t ^ 2 < 1 ^ 2 := (sq_lt_sq₀ hp.le zero_le_one).mpr hl
  have hn : escapeOrbit t * (escapeOrbit t ^ 2 - 1) < 0 :=
    mul_neg_of_pos_of_neg hp (by linarith)
  unfold V'
  exact ne_of_lt (by nlinarith only [hn])

theorem escapeOrbit_limits :
    Tendsto escapeOrbit atBot (𝓝 0) ∧ Tendsto escapeOrbit atTop (𝓝 1) := by
  constructor
  · have harg : Tendsto (fun t : ℝ => -2 * t) atBot atTop :=
      tendsto_id.const_mul_atBot_of_neg (by norm_num)
    have hd : Tendsto (decay 1 2) atBot atTop := by
      change Tendsto (fun t : ℝ => 1 * Real.exp (-2 * t)) atBot atTop
      simpa only [one_mul, Function.comp_def] using Real.tendsto_exp_atTop.comp harg
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop hd))
  · have hd := tendsto_decay_atTop 1 (by norm_num : (0 : ℝ) < 2)
    have hu : Tendsto (fun t => 1 + decay 1 2 t) atTop (𝓝 1) := by
      simpa using hd.const_add 1
    change Tendsto (fun t => (Real.sqrt (1 + decay 1 2 t))⁻¹) atTop (𝓝 1)
    simpa only [Function.comp_def, Real.sqrt_one, inv_one] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hu).inv₀ (by simp)

/-- Arbitrarily small initial displacements reach a fixed positive distance in forward time. -/
theorem origin_unstable :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ x : ℝ → ℝ, GradientFlow 0 x ∧
      |x 0| < δ ∧ ∃ t : ℝ, 0 ≤ t ∧ ε ≤ |x t| := by
  refine ⟨escapeOrbit 0, (escapeOrbit_mem 0).1, fun δ hδ => ?_⟩
  obtain ⟨s, hsmall, hneg⟩ :=
    ((escapeOrbit_limits.1.eventually_lt_const hδ).and (eventually_le_atBot (0 : ℝ))).exists
  refine ⟨fun t => escapeOrbit (t + s), fun t => ?_, ?_, -s, neg_nonneg.mpr hneg, ?_⟩
  · simpa only [Function.comp_def, mul_one] using
      (escapeOrbit_flow (t + s)).comp t ((hasDerivAt_id' t).add_const s)
  · simpa [abs_of_pos (escapeOrbit_mem s).1] using hsmall
  · simp [abs_of_pos (escapeOrbit_mem 0).1]

end

end DDF.Interop.ContinuousLyapunovDynamics
