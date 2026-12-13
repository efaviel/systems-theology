import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Reality.TimeCausationAndPersistence
import Mathlib

/-!
# Minkowski intervals and causal order

Time is the first coordinate and the speed of light is one. The spatial factor
is a real inner product space. Taking it to be the real line or Euclidean
three-space gives the two coordinate models below. The product metric describes
the topology, while the indefinite form determines the causal cones.

Spatial indices `0`, `1` and `2` denote the Cartesian coordinates `x`, `y` and `z`.
A positive causal step includes light rays and excludes its initial event.
Closed causal diamonds contain both tips whenever the tips are causally ordered.
-/

namespace DDF.Physics.SpacetimeCausalityAndRelativity

open scoped InnerProductSpace
open Relation
open DDF.Foundations.CausalGraphsAndProvenance
open DDF.Reality.TimeCausationAndPersistence (CausalHistory)

noncomputable section

abbrev Minkowski (E : Type*) := ℝ × E
abbrev Minkowski11 := Minkowski ℝ
abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev Minkowski13 := Minkowski Space3

variable {E : Type*} [NormedAddCommGroup E]

section

variable [InnerProductSpace ℝ E]

/-- The Minkowski pairing with negative time signature. -/
def eta (u w : Minkowski E) : ℝ := -u.1 * w.1 + ⟪u.2, w.2⟫_ℝ

/-- Signed squared interval between two events. -/
def interval (u w : Minkowski E) : ℝ := eta (w - u) (w - u)

def Timelike (u : Minkowski E) : Prop := eta u u < 0
/-- The quadratic null cone includes its vertex. -/
def Null (u : Minkowski E) : Prop := eta u u = 0
def Spacelike (u : Minkowski E) : Prop := 0 < eta u u

theorem eta_plane (u w : Minkowski11) : eta u w = -u.1 * w.1 + u.2 * w.2 := by
  rw [eta, Real.inner_apply]

theorem eta_space (u w : Minkowski13) :
    eta u w = -u.1 * w.1 + u.2 0 * w.2 0 + u.2 1 * w.2 1 + u.2 2 * w.2 2 := by
  simp only [eta, PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
  ring

theorem eta_self (u : Minkowski E) : eta u u = ‖u.2‖ ^ 2 - u.1 ^ 2 := by
  rw [eta, real_inner_self_eq_norm_sq]
  ring

/-- The sign tests are exhaustive and pairwise disjoint. -/
theorem causal_classification (u : Minkowski E) :
    (Timelike u ∨ Null u ∨ Spacelike u) ∧
    ¬ (Timelike u ∧ Null u) ∧ ¬ (Null u ∧ Spacelike u) ∧ ¬ (Timelike u ∧ Spacelike u) := by
  unfold Timelike Null Spacelike
  exact ⟨lt_trichotomy _ _, fun h => h.1.ne h.2, fun h => h.2.ne' h.1,
    fun h => lt_asymm h.1 h.2⟩

/-- Strict future reachability allows equality in the spatial speed bound. -/
def CausalFuture (u w : Minkowski E) : Prop :=
  u.1 < w.1 ∧ ‖w.2 - u.2‖ ^ 2 ≤ (w.1 - u.1) ^ 2

theorem causalFuture_plane (u w : Minkowski11) :
    CausalFuture u w ↔ u.1 < w.1 ∧ (w.2 - u.2) ^ 2 ≤ (w.1 - u.1) ^ 2 := by
  simp [CausalFuture, Real.norm_eq_abs]

theorem causalFuture_space (u w : Minkowski13) :
    CausalFuture u w ↔ u.1 < w.1 ∧
      (w.2 0 - u.2 0) ^ 2 + (w.2 1 - u.2 1) ^ 2 + (w.2 2 - u.2 2) ^ 2 ≤
        (w.1 - u.1) ^ 2 := by
  simp [CausalFuture, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc]

theorem causalFuture_iff_interval (u w : Minkowski E) :
    CausalFuture u w ↔ u.1 < w.1 ∧ interval u w ≤ 0 := by
  simp only [CausalFuture, interval, eta_self, Prod.fst_sub, Prod.snd_sub, sub_nonpos]

theorem causalFuture_iff_timelike_or_null (u w : Minkowski E) :
    CausalFuture u w ↔ u.1 < w.1 ∧ (Timelike (w - u) ∨ Null (w - u)) := by
  rw [causalFuture_iff_interval, interval, le_iff_lt_or_eq]
  rfl

end

/-- The reflexive causal relation in a form suited to the triangle inequality. -/
def CausalLE (u w : Minkowski E) : Prop := dist u.2 w.2 ≤ w.1 - u.1

theorem causalFuture_iff_time_and_le (u w : Minkowski E) :
    CausalFuture u w ↔ u.1 < w.1 ∧ CausalLE u w := by
  unfold CausalFuture CausalLE
  rw [dist_comm u.2 w.2, dist_eq_norm_sub]
  exact and_congr_right fun h => sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr h.le)

theorem CausalLE.trans {u w z : Minkowski E} (h : CausalLE u w) (k : CausalLE w z) :
    CausalLE u z := calc
  dist u.2 z.2 ≤ dist u.2 w.2 + dist w.2 z.2 := dist_triangle _ _ _
  _ ≤ (w.1 - u.1) + (z.1 - w.1) := add_le_add h k
  _ = z.1 - u.1 := by ring

theorem causalFuture_trans {u w z : Minkowski E} (h : CausalFuture u w) (k : CausalFuture w z) :
    CausalFuture u z := by
  obtain ⟨ht, hs⟩ := (causalFuture_iff_time_and_le _ _).mp h
  obtain ⟨kt, ks⟩ := (causalFuture_iff_time_and_le _ _).mp k
  exact (causalFuture_iff_time_and_le _ _).mpr ⟨ht.trans kt, hs.trans ks⟩

theorem causalFuture_irrefl (u : Minkowski E) : ¬ CausalFuture u u := fun h => lt_irrefl _ h.1

instance : IsStrictOrder (Minkowski E) CausalFuture where
  irrefl := causalFuture_irrefl
  trans _ _ _ := causalFuture_trans

/-- At equal times the closed cone intersects the spatial slice only at its tip. -/
theorem causalLE_iff_eq_or_future (u w : Minkowski E) :
    CausalLE u w ↔ u = w ∨ CausalFuture u w := by
  constructor
  · intro h
    have ht : u.1 ≤ w.1 := sub_nonneg.mp ((dist_nonneg).trans h)
    rcases ht.eq_or_lt with eq | lt
    · left
      have hd : dist u.2 w.2 ≤ 0 := by simpa [CausalLE, eq] using h
      exact Prod.ext eq (dist_le_zero.mp hd)
    · exact Or.inr ((causalFuture_iff_time_and_le _ _).mpr ⟨lt, h⟩)
  · rintro (rfl | h)
    · simp [CausalLE]
    · exact ((causalFuture_iff_time_and_le _ _).mp h).2

/-! ## Positive paths, reachability and closed diamonds -/

/-- Coordinate time supplies the real clock of the spacetime causal history. -/
def causalHistory (E : Type*) [NormedAddCommGroup E] :
    CausalHistory (Minkowski E) ℝ where
  step := CausalFuture
  date := Prod.fst
  advances h := h.1

theorem time_lt_of_causal_path {u w : Minkowski E} (path : TransGen CausalFuture u w) :
    u.1 < w.1 :=
  rank_lt_of_transGen (causalHistory E).date (fun _ _ h => (causalHistory E).advances h) path

theorem no_closed_causal_path (u : Minkowski E) : ¬ TransGen CausalFuture u u :=
  fun path => lt_irrefl _ (time_lt_of_causal_path path)

/-- A broken causal line has exactly the same endpoint reach as a single causal segment. -/
theorem causal_path_iff (u w : Minkowski E) : TransGen CausalFuture u w ↔ CausalFuture u w := by
  refine ⟨fun path => ?_, TransGen.single⟩
  induction path with
  | single h => exact h
  | tail _ h ih => exact causalFuture_trans ih h

/-- The history's bundled partial order agrees with the closed metric cone. -/
theorem occurrence_le_iff (u w : (causalHistory E).Occurrence) :
    u ≤ w ↔ CausalLE u.stage w.stage := by
  change ReflTransGen CausalFuture u.stage w.stage ↔ _
  rw [reflTransGen_iff_eq_or_transGen, causal_path_iff, causalLE_iff_eq_or_future, eq_comm]

def causalDiamond (u w : Minkowski E) : Set (Minkowski E) :=
  {z | CausalLE u z ∧ CausalLE z w}

/-- A diamond is inhabited exactly when its tips are causally ordered. -/
theorem causalDiamond_nonempty_iff (u w : Minkowski E) :
    (causalDiamond u w).Nonempty ↔ CausalLE u w := by
  refine ⟨fun ⟨z, huz, hzw⟩ => huz.trans hzw, fun h => ⟨u, ?_, h⟩⟩
  simp [CausalLE]

/-- Both inequalities defining the closed diamond are stable under limits. -/
theorem isClosed_causalDiamond (u w : Minkowski E) : IsClosed (causalDiamond u w) := by
  change IsClosed ({z : Minkowski E | dist u.2 z.2 ≤ z.1 - u.1} ∩
    {z : Minkowski E | dist z.2 w.2 ≤ w.1 - z.1})
  apply IsClosed.inter
  · exact isClosed_le (continuous_const.dist continuous_snd) (continuous_fst.sub continuous_const)
  · exact isClosed_le (continuous_snd.dist continuous_const) (continuous_const.sub continuous_fst)

/-- In particular, the diamonds of both finite-dimensional models are compact. -/
theorem isCompact_causalDiamond [ProperSpace E] (u w : Minkowski E) :
    IsCompact (causalDiamond u w) := by
  apply (isCompact_closedBall u (w.1 - u.1)).of_isClosed_subset (isClosed_causalDiamond _ _)
  intro z hz
  obtain ⟨huz, hzw⟩ := hz
  change dist u.2 z.2 ≤ z.1 - u.1 at huz
  change dist z.2 w.2 ≤ w.1 - z.1 at hzw
  have h₁ := sub_nonneg.mp (dist_nonneg.trans huz)
  have h₂ := sub_nonneg.mp (dist_nonneg.trans hzw)
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr h₁), dist_comm z.2 u.2]
  exact ⟨by linarith, by linarith⟩

/-! ## Lorentz boosts -/

/-- Lorentz factor in units with light speed one. Its physical domain is `|v| < 1`. -/
def gamma (v : ℝ) : ℝ := 1 / Real.sqrt (1 - v ^ 2)

private theorem radicand_pos {v : ℝ} (hv : |v| < 1) : 0 < 1 - v ^ 2 := by
  obtain ⟨lo, hi⟩ := abs_lt.mp hv
  nlinarith [mul_pos (sub_pos.mpr hi) (show 0 < 1 + v by linarith)]

theorem gamma_pos {v : ℝ} (hv : |v| < 1) : 0 < gamma v :=
  one_div_pos.mpr (Real.sqrt_pos.2 (radicand_pos hv))

theorem gamma_identity {v : ℝ} (hv : |v| < 1) : gamma v ^ 2 * (1 - v ^ 2) = 1 := by
  have h := radicand_pos hv
  rw [gamma, div_pow, one_pow, Real.sq_sqrt h.le, one_div, inv_mul_cancel₀ h.ne']

theorem gamma_neg (v : ℝ) : gamma (-v) = gamma v := by simp [gamma]

variable [InnerProductSpace ℝ E]

/-- In the plane spanned by time and a unit vector `n`, the boost sends
`(t, a)` to `(γ(t - va), γ(a - vt))`. Its spatial correction is parallel to `n`. -/
def boost (n : E) (v : ℝ) : Minkowski E →ₗ[ℝ] Minkowski E :=
  let time := LinearMap.fst ℝ ℝ E
  let space := LinearMap.snd ℝ ℝ E
  let axis := (innerₗ E n).comp space
  let newAxis := gamma v • (axis - v • time)
  (gamma v • (time - v • axis)).prod (space + (newAxis - axis).smulRight n)

private theorem boost_time (n : E) (v : ℝ) (u : Minkowski E) :
    (boost n v u).1 = gamma v * (u.1 - v * ⟪n, u.2⟫_ℝ) := rfl

private theorem boost_space (n : E) (v : ℝ) (u : Minkowski E) :
    (boost n v u).2 = u.2 + (gamma v * (⟪n, u.2⟫_ℝ - v * u.1) - ⟪n, u.2⟫_ℝ) • n := rfl

theorem boost_parallel {n : E} (hn : ‖n‖ = 1) (v : ℝ) (u : Minkowski E) :
    ⟪n, (boost n v u).2⟫_ℝ = gamma v * (⟪n, u.2⟫_ℝ - v * u.1) := by
  rw [boost_space, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

theorem boost_transverse {n m : E} (hm : ⟪m, n⟫_ℝ = 0) (v : ℝ) (u : Minkowski E) :
    ⟪m, (boost n v u).2⟫_ℝ = ⟪m, u.2⟫_ℝ := by
  simp [boost_space, inner_add_right, real_inner_smul_right, hm]

/-- Preservation of the full bilinear pairing, for two independent arguments. -/
theorem eta_boost {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (u w : Minkowski E) :
    eta (boost n v u) (boost n v w) = eta u w := by
  simp only [eta, boost_time, boost_space, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq n, hn, one_pow,
    real_inner_comm n u.2]
  linear_combination (-u.1 * w.1 + ⟪n, u.2⟫_ℝ * ⟪n, w.2⟫_ℝ) * gamma_identity hv

theorem eta_self_boost {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (u : Minkowski E) :
    eta (boost n v u) (boost n v u) = eta u u := eta_boost hn hv u u

theorem interval_boost {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (u w : Minkowski E) :
    interval (boost n v u) (boost n v w) = interval u w := by
  simpa only [interval, map_sub] using eta_self_boost hn hv (w - u)

theorem boost_classification {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (u : Minkowski E) :
    (Timelike (boost n v u) ↔ Timelike u) ∧ (Null (boost n v u) ↔ Null u) ∧
      (Spacelike (boost n v u) ↔ Spacelike u) := by
  simp only [Timelike, Null, Spacelike, eta_self_boost hn hv, iff_self, and_self]

/-- Changing the sign of the velocity gives the inverse on the entire space. -/
theorem boost_inverse {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (u : Minkowski E) :
    boost n (-v) (boost n v u) = u := by
  have restore (a b : ℝ) :
      gamma v * (gamma v * (a - v * b) - -v * (gamma v * (b - v * a))) = a := by
    linear_combination a * gamma_identity hv
  apply Prod.ext
  · rw [boost_time, boost_parallel hn, boost_time, gamma_neg, restore]
  · rw [boost_space, boost_parallel hn, boost_time, gamma_neg, restore, boost_space,
      add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]

/-- Cauchy-Schwarz gives a strict positive transformed time even on the null boundary. -/
theorem boost_preserves_future {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1)
    {u w : Minkowski E} (h : CausalFuture u w) : CausalFuture (boost n v u) (boost n v w) := by
  obtain ⟨ht, hs⟩ := (causalFuture_iff_time_and_le _ _).mp h
  have bound : |⟪n, w.2 - u.2⟫_ℝ| ≤ w.1 - u.1 := calc
    |⟪n, w.2 - u.2⟫_ℝ| ≤ ‖w.2 - u.2‖ := by simpa [hn] using abs_real_inner_le_norm n (w.2 - u.2)
    _ = dist u.2 w.2 := by rw [dist_comm, dist_eq_norm_sub]
    _ ≤ w.1 - u.1 := hs
  have margin : v * ⟪n, w.2 - u.2⟫_ℝ < w.1 - u.1 := calc
    _ ≤ |v * ⟪n, w.2 - u.2⟫_ℝ| := le_abs_self _
    _ ≤ |v| * (w.1 - u.1) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left bound (abs_nonneg _)
    _ < 1 * (w.1 - u.1) := mul_lt_mul_of_pos_right hv (sub_pos.mpr ht)
    _ = _ := one_mul _
  apply (causalFuture_iff_interval _ _).mpr
  refine ⟨?_, (interval_boost hn hv u w) ▸ ((causalFuture_iff_interval _ _).mp h).2⟩
  rw [boost_time, boost_time]
  apply mul_lt_mul_of_pos_left _ (gamma_pos hv)
  rw [inner_sub_right] at margin
  linarith only [margin]

/-- A boost both preserves and reflects causal precedence. -/
theorem causalFuture_boost_iff {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (u w : Minkowski E) :
    CausalFuture (boost n v u) (boost n v w) ↔ CausalFuture u w := by
  refine ⟨fun h => ?_, boost_preserves_future hn hv⟩
  have back := boost_preserves_future hn (v := -v) (by simpa using hv) h
  simpa only [boost_inverse hn hv] using back

/-- A Lorentz boost acts on the partial order supplied by the causal history. -/
def boostOrderIso {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) :
    (causalHistory E).Occurrence ≃o (causalHistory E).Occurrence where
  toFun u := ⟨boost n v u.stage⟩
  invFun u := ⟨boost n (-v) u.stage⟩
  left_inv u := CausalHistory.Occurrence.ext (boost_inverse hn hv u.stage)
  right_inv u := by
    apply CausalHistory.Occurrence.ext
    simpa only [neg_neg] using boost_inverse hn (v := -v) (by simpa using hv) u.stage
  map_rel_iff' := by
    intro u w
    rw [occurrence_le_iff, occurrence_le_iff, causalLE_iff_eq_or_future,
      causalLE_iff_eq_or_future]
    have inverse : Function.LeftInverse (boost n (-v)) (boost n v) := boost_inverse hn hv
    exact or_congr inverse.injective.eq_iff (causalFuture_boost_iff hn hv u.stage w.stage)

/-! ## Null coordinates and concrete configurations -/

/-- In one spatial dimension the closed order is coordinatewise in `(t - x, t + x)`. -/
theorem causalLE_plane_iff_null_coordinates (u w : Minkowski11) :
    CausalLE u w ↔ u.1 - u.2 ≤ w.1 - w.2 ∧ u.1 + u.2 ≤ w.1 + w.2 := by
  rw [CausalLE, Real.dist_eq, abs_le]
  constructor <;> rintro ⟨lo, hi⟩ <;> constructor <;> linarith

/-- The two null coordinates scale reciprocally under the ordinary plane boost. -/
theorem plane_boost_null_coordinates {v : ℝ} (hv : |v| < 1) (u : Minkowski11) :
    let w := boost (1 : ℝ) v u
    w.1 - w.2 = (gamma v * (1 + v)) * (u.1 - u.2) ∧
    w.1 + w.2 = (gamma v * (1 - v)) * (u.1 + u.2) ∧
    (gamma v * (1 + v)) * (gamma v * (1 - v)) = 1 := by
  dsimp only
  simp only [boost_time, boost_space, Real.inner_apply, one_mul, smul_eq_mul, mul_one]
  refine ⟨by ring, by ring, ?_⟩
  linear_combination gamma_identity hv

/-- A point on a straight light ray and a return to the same spatial location.
Each leg is null, while the total displacement is timelike. -/
theorem broken_light_ray :
    ∃ p q : Minkowski13, CausalFuture 0 p ∧ Null p ∧ CausalFuture p q ∧
      Null (q - p) ∧ CausalFuture 0 q ∧ Timelike q := by
  let p : Minkowski13 := (13, !₂[3, 4, 12])
  let q : Minkowski13 := (26, 0)
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [causalFuture_space, Null, Timelike, eta_space, p, q,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- A spacelike pair can reverse coordinate time under a subluminal boost.
Its members remain incomparable in both frames. -/
theorem spacelike_time_reversal :
    ∃ (p : Minkowski11) (v : ℝ), |v| < 1 ∧ 0 < p.1 ∧ (boost (1 : ℝ) v p).1 < 0 ∧
      Spacelike p ∧ ¬ CausalFuture 0 p ∧ ¬ CausalFuture p 0 ∧
      ¬ CausalFuture 0 (boost (1 : ℝ) v p) ∧ ¬ CausalFuture (boost (1 : ℝ) v p) 0 := by
  let p : Minkowski11 := (1, 2)
  let v : ℝ := 3 / 5
  have hv : |v| < 1 := by norm_num [v]
  have hn : ‖(1 : ℝ)‖ = 1 := norm_one
  have forward : ¬ CausalFuture 0 p := by norm_num [causalFuture_plane, p]
  have back : ¬ CausalFuture p 0 := by norm_num [causalFuture_plane, p]
  refine ⟨p, v, hv, by norm_num [p], ?_, by norm_num [Spacelike, eta_plane, p],
    forward, back, ?_, ?_⟩
  · rw [boost_time]
    exact mul_neg_of_pos_of_neg (gamma_pos hv) (by norm_num [Real.inner_apply, p, v])
  · simpa only [map_zero] using fun h => forward ((causalFuture_boost_iff hn hv 0 p).mp h)
  · simpa only [map_zero] using fun h => back ((causalFuture_boost_iff hn hv p 0).mp h)

end

end DDF.Physics.SpacetimeCausalityAndRelativity
