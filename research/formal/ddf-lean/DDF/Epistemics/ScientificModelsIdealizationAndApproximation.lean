import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib

/-!
# Idealization, forecast error, and equilibrium selection

A local model defect is propagated only through the remaining forecast steps.
The resulting finite geometric sum is sharp, even for affine maps of the line.
A threshold observation is reliable when its margin covers both the propagated
state error and the calibration error of the observation.

At a saddle-node, a uniform perturbation changes the number of fixed points.
In a quartic energy landscape, arbitrarily close force fields select separated
ground states.
-/

namespace DDF.Epistemics.ScientificModelsIdealizationAndApproximation

open Finset Function Set
open scoped BigOperators NNReal

noncomputable section

section Forecasts

variable {X : Type*} [PseudoMetricSpace X] {f g : X → X} {L : ℝ≥0}

/-- Accumulated local defects at time `n`, indexed by their age.
The most recent defect has age zero and weight one. -/
def accumulatedDefect (L : ℝ) (δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, L ^ j * δ (n - 1 - j)

theorem accumulatedDefect_succ (L : ℝ) (δ : ℕ → ℝ) (n : ℕ) :
    accumulatedDefect L δ (n + 1) = L * accumulatedDefect L δ n + δ n := by
  unfold accumulatedDefect
  rw [sum_range_succ' _ n, mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show n - (j + 1) = n - 1 - j by omega, pow_succ', mul_assoc]

/-- The measured path may have a different initial state and a different defect
at each step. Only the observed prefix needs to satisfy the defect estimates. -/
theorem forecast_with_local_defects (hf : LipschitzWith L f)
    (x : X) (y : ℕ → X) (δ : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ i < n, dist (f (y i)) (y (i + 1)) ≤ δ i) :
    dist (f^[n] x) (y n) ≤ (L : ℝ) ^ n * dist x (y 0) + accumulatedDefect L δ n := by
  induction n with
  | zero => simp [accumulatedDefect]
  | succ n ih =>
    have hprev := ih fun i hi => hstep i (Nat.lt_succ_of_lt hi)
    rw [iterate_succ_apply', accumulatedDefect_succ, pow_succ']
    calc
      dist (f (f^[n] x)) (y (n + 1))
          ≤ dist (f (f^[n] x)) (f (y n)) + dist (f (y n)) (y (n + 1)) :=
            dist_triangle _ _ _
      _ ≤ L * ((L : ℝ) ^ n * dist x (y 0) + accumulatedDefect L δ n) + δ n :=
            add_le_add (hf.dist_le_mul_of_le hprev) (hstep n (Nat.lt_succ_self n))
      _ = _ := by ring

/-- Distinct initial states contribute a separate, multiplicatively propagated
error. The one-step model discrepancy is evaluated along the real orbit. -/
theorem forecast_dist_le (hf : LipschitzWith L f) {ε : ℝ}
    (hfit : ∀ z, dist (f z) (g z) ≤ ε) (x y : X) (n : ℕ) :
    dist (f^[n] x) (g^[n] y) ≤
      (L : ℝ) ^ n * dist x y + ε * ∑ j ∈ range n, (L : ℝ) ^ j := by
  have h := forecast_with_local_defects hf x (fun i => g^[i] y) (fun _ => ε) n
    (fun i _ => by simpa only [iterate_succ_apply'] using hfit (g^[i] y))
  simpa only [iterate_zero_apply, accumulatedDefect, ← sum_mul, mul_comm ε] using h

/-- Real forecasts from a common initial state satisfy the exact geometric
error bound, including the nonexpansive case and the empty horizon. -/
theorem forecast_abs_sub_le {f g : ℝ → ℝ} (hf : LipschitzWith L f) {ε : ℝ}
    (hfit : ∀ z, |f z - g z| ≤ ε) (x : ℝ) (n : ℕ) :
    |f^[n] x - g^[n] x| ≤ ε * ∑ j ∈ range n, (L : ℝ) ^ j := by
  have hdist z : dist (f z) (g z) ≤ ε := by simpa only [Real.dist_eq] using hfit z
  simpa only [dist_self, mul_zero, zero_add, Real.dist_eq] using forecast_dist_le hf hdist x x n

/-- For a contraction the forecast error from a common state has a single
bound valid at every horizon. -/
theorem contracting_forecast_dist_le (hf : LipschitzWith L f) (hL : L < 1) {ε : ℝ}
    (hfit : ∀ z, dist (f z) (g z) ≤ ε) (x : X) (n : ℕ) :
    dist (f^[n] x) (g^[n] x) ≤ ε / (1 - (L : ℝ)) := by
  have hε : 0 ≤ ε := dist_nonneg.trans (hfit x)
  have hden : 0 < 1 - (L : ℝ) := sub_pos.mpr (show (L : ℝ) < 1 from hL)
  have h := forecast_dist_le hf hfit x x n
  simp only [dist_self, mul_zero, zero_add] at h
  apply h.trans
  rw [le_div_iff₀ hden, mul_assoc, geom_sum_mul_neg]
  nlinarith only [mul_nonneg hε (pow_nonneg L.coe_nonneg n)]

end Forecasts

section Sharpness

/-- A constant additive bias at each step permits an exact orbit calculation. -/
def affineStep (L b x : ℝ) : ℝ := L * x + b

theorem affineStep_iterate (L b x : ℝ) (n : ℕ) :
    (affineStep L b)^[n] x = L ^ n * x + b * ∑ j ∈ range n, L ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, affineStep, pow_succ', geom_sum_succ]
    ring

/-- A single pair of affine maps attains the forecast bound at every horizon,
from every initial state and for every nonnegative defect and Lipschitz rate. -/
theorem affine_attains_forecast_bound (L : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ f g : ℝ → ℝ, LipschitzWith L f ∧ (∀ x, |f x - g x| = ε) ∧
      ∀ x n, |f^[n] x - g^[n] x| = ε * ∑ j ∈ range n, (L : ℝ) ^ j := by
  refine ⟨affineStep L 0, affineStep L ε, LipschitzWith.of_dist_le_mul ?_, ?_, ?_⟩
  · intro x y
    simp only [Real.dist_eq, affineStep, add_zero, ← mul_sub, abs_mul, abs_of_nonneg L.coe_nonneg]
    exact le_rfl
  · intro x
    simp [affineStep, abs_of_nonneg hε]
  · intro x n
    have hsum : 0 ≤ ∑ j ∈ range n, (L : ℝ) ^ j :=
      sum_nonneg fun j _ => pow_nonneg L.coe_nonneg j
    rw [affineStep_iterate, affineStep_iterate]
    simp [abs_of_nonneg (mul_nonneg hε hsum)]

/-- Even a unit Lipschitz rate allows arbitrarily large error over time.
The same two models work for all proposed error ceilings. -/
theorem nonexpansive_unbounded_forecast {ε : ℝ} (hε : 0 < ε) :
    ∃ f g : ℝ → ℝ, LipschitzWith 1 f ∧ (∀ x, |f x - g x| = ε) ∧
      ∀ B : ℝ, ∃ n : ℕ, B < |f^[n] 0 - g^[n] 0| := by
  obtain ⟨f, g, hL, hfit, hsharp⟩ := affine_attains_forecast_bound 1 hε.le
  refine ⟨f, g, hL, hfit, fun B => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ε)
  refine ⟨n, ?_⟩
  rw [hsharp, NNReal.coe_one, one_geom_sum, mul_comm]
  exact (div_lt_iff₀ hε).mp hn

end Sharpness

section Verdicts

/-- For a nonnegative radius, the closed uncertainty interval stays on the same
strict side of a threshold exactly when the nominal distance exceeds the radius.
At equality the threshold itself witnesses failure. -/
theorem threshold_margin_iff (a θ ε : ℝ) (hε : 0 ≤ ε := by positivity) :
    ε < |a - θ| ↔ ∀ b, |a - b| ≤ ε →
      (a < θ ∧ b < θ) ∨ (θ < a ∧ θ < b) := by
  constructor
  · intro hmargin b herr
    obtain ⟨hlo, hhi⟩ := abs_le.mp herr
    have hne : a ≠ θ := sub_ne_zero.mp (abs_pos.mp (hε.trans_lt hmargin))
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hmargin
      exact Or.inl ⟨h, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at hmargin
      exact Or.inr ⟨h, by linarith⟩
  · intro h
    by_contra! hsmall
    rcases h θ hsmall with hleft | hright
    · exact (lt_irrefl θ) hleft.2
    · exact (lt_irrefl θ) hright.2

/-- A Lipschitz observable converts state error into measurement units.
Adding a calibration allowance gives a margin test for the real verdict. -/
theorem forecast_threshold_verdict {X : Type*} [PseudoMetricSpace X] {f g : X → X}
    {q r : X → ℝ} {L K : ℝ≥0} {ε η θ : ℝ} (hf : LipschitzWith L f)
    (hfit : ∀ z, dist (f z) (g z) ≤ ε) (hq : LipschitzWith K q)
    (hcal : ∀ z, |q z - r z| ≤ η) (x : X) (n : ℕ)
    (hmargin : K * (ε * ∑ j ∈ range n, (L : ℝ) ^ j) + η < |q (f^[n] x) - θ|) :
    (q (f^[n] x) < θ ∧ r (g^[n] x) < θ) ∨ (θ < q (f^[n] x) ∧ θ < r (g^[n] x)) := by
  have hstate := forecast_dist_le hf hfit x x n
  simp only [dist_self, mul_zero, zero_add] at hstate
  have herr : |q (f^[n] x) - r (g^[n] x)| ≤ K * (ε * ∑ j ∈ range n, (L : ℝ) ^ j) + η := calc
    _ ≤ |q (f^[n] x) - q (g^[n] x)| + |q (g^[n] x) - r (g^[n] x)| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (by simpa only [Real.dist_eq] using hq.dist_le_mul_of_le hstate)
      (hcal (g^[n] x))
  exact (threshold_margin_iff _ _ _ ((abs_nonneg _).trans herr)).mp hmargin _ herr

end Verdicts

section SaddleNode

/-- A unit time step in the saddle-node normal form with parameter `μ`. -/
def saddleStep (μ x : ℝ) : ℝ := x + (μ - x ^ 2)

/-- The fixed points exist exactly on the nonnegative parameter half-line.
At the origin the two square-root branches coincide. -/
theorem saddle_fixed_iff (μ x : ℝ) :
    IsFixedPt (saddleStep μ) x ↔ 0 ≤ μ ∧ (x = Real.sqrt μ ∨ x = -Real.sqrt μ) := by
  change x + (μ - x ^ 2) = x ↔ _
  constructor
  · intro hx
    have hs : x ^ 2 = μ := by linarith
    have hμ : 0 ≤ μ := hs ▸ sq_nonneg x
    exact ⟨hμ, sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (Real.sq_sqrt hμ).symm)⟩
  · rintro ⟨hμ, rfl | rfl⟩ <;> nlinarith only [Real.sq_sqrt hμ]

/-- Exact robustness radius for the verdict that a fixed point exists.
On the positive side a perturbation may reach zero and retain a fixed point.
On the negative side even reaching zero changes the verdict. -/
theorem saddle_existence_robust_iff (μ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ ν, |μ - ν| ≤ ε →
      ((∃ x, IsFixedPt (saddleStep ν) x) ↔ ∃ x, IsFixedPt (saddleStep μ) x)) ↔
      ε ≤ μ ∨ μ < -ε := by
  have hex (p : ℝ) : (∃ x, IsFixedPt (saddleStep p) x) ↔ 0 ≤ p := by
    constructor
    · rintro ⟨x, hx⟩
      exact ((saddle_fixed_iff p x).mp hx).1
    · intro hp
      exact ⟨Real.sqrt p, (saddle_fixed_iff _ _).mpr ⟨hp, Or.inl rfl⟩⟩
  simp only [hex]
  constructor
  · intro h
    by_cases hμ : 0 ≤ μ
    · have hleft := (h (μ - ε) (by simp [abs_of_nonneg hε])).mpr hμ
      exact Or.inl (by linarith)
    · have hright := (h (μ + ε) (by simp [abs_of_nonneg hε])).not.mpr hμ
      exact Or.inr (by linarith)
  · intro h ν herr
    obtain ⟨hlo, hhi⟩ := abs_le.mp herr
    rcases h with h | h
    · exact iff_of_true (by linarith) (by linarith)
    · exact iff_of_false (by linarith) (by linarith)

/-- Uniformly small changes of the update map unfold a single fixed point
into two distinct fixed points on one side and none on the other. -/
theorem saddle_node_fragility {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ℝ, 0 < μ ∧
      (∀ x, |saddleStep μ x - saddleStep (-μ) x| < ε) ∧
      (∀ x, IsFixedPt (saddleStep 0) x ↔ x = 0) ∧
      (∀ x, ¬ IsFixedPt (saddleStep (-μ)) x) ∧
      ∃ a b, a < b ∧ ∀ x, IsFixedPt (saddleStep μ) x ↔ x = a ∨ x = b := by
  let μ := ε / 4
  have hμ : 0 < μ := by dsimp [μ]; positivity
  refine ⟨μ, hμ, fun x => ?_, fun x => ?_, fun x hx => ?_,
    -Real.sqrt μ, Real.sqrt μ, by linarith [Real.sqrt_pos.2 hμ], fun x => ?_⟩
  · rw [show saddleStep μ x - saddleStep (-μ) x = 2 * μ by unfold saddleStep; ring,
      abs_of_pos (by positivity : 0 < 2 * μ)]
    dsimp [μ]
    linarith
  · simp [saddle_fixed_iff]
  · exact (not_le.mpr (neg_lt_zero.mpr hμ)) ((saddle_fixed_iff _ _).mp hx).1
  · rw [saddle_fixed_iff, and_iff_right hμ.le, or_comm]

end SaddleNode

section Landau

open DDF.Foundations.DynamicalSystemsAndControl

/-- Prescribing a stationary point `a` prescribes its field. The full energy
gap then factors into a squared displacement and a quadratic remainder. -/
theorem landau_stationary_energy_gap (a x : ℝ) :
    V (a ^ 3 - a) x - V (a ^ 3 - a) a =
      (x - a) ^ 2 * ((x + a) ^ 2 + 2 * (a ^ 2 - 1)) / 4 := by
  unfold V freeEnergy
  ring

/-- A prescribed stationary point strictly outside the two zero-field wells
is the unique global minimizer at its prescribed field. -/
theorem landau_unique_ground_state {a : ℝ} (ha : 1 < a ^ 2) (x : ℝ) :
    IsMinOn (V (a ^ 3 - a)) univ x ↔ x = a := by
  have hstrict (y : ℝ) (hy : y ≠ a) : V (a ^ 3 - a) a < V (a ^ 3 - a) y := by
    rw [← sub_pos, landau_stationary_energy_gap]
    have hquad : 0 < (y + a) ^ 2 + 2 * (a ^ 2 - 1) := by linarith [sq_nonneg (y + a)]
    exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) hquad) (by norm_num)
  rw [isMinOn_univ_iff]
  constructor
  · intro hx
    by_contra hne
    exact (not_lt_of_ge (hx a)) (hstrict x hne)
  · intro hxa
    subst x
    intro y
    rcases eq_or_ne y a with rfl | hy
    · exact le_rfl
    · exact (hstrict y hy).le

/-- Opposite fields of arbitrarily small total separation select unique ground
states more than two units apart. Smallness holds uniformly for the energy
derivatives on the whole line. At zero field both wells minimize exactly. -/
theorem landau_phase_fragility {ε : ℝ} (hε : 0 < ε) :
    ∃ h a : ℝ, 0 < h ∧ 2 * h < ε ∧ 1 < a ∧
      (∀ x, |deriv (V h) x - deriv (V (-h)) x| < ε) ∧
      (∀ x, IsMinOn (V 0) univ x ↔ x = -1 ∨ x = 1) ∧
      (∀ x, IsMinOn (V h) univ x ↔ x = a) ∧
      (∀ x, IsMinOn (V (-h)) univ x ↔ x = -a) := by
  let t := min 1 (ε / 16)
  let a := 1 + t
  let h := a ^ 3 - a
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htε : t ≤ ε / 16 := min_le_right _ _
  have ha : 1 < a := by dsimp [a]; linarith
  have hsq : 1 < a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hh : 0 < h := by
    change 0 < a ^ 3 - a
    nlinarith only [mul_pos (by linarith : 0 < a) (sub_pos.mpr hsq)]
  have hsmall : 2 * h < ε := by
    have h₂ := mul_nonneg ht.le (sub_nonneg.mpr ht₁)
    have h₃ := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₁)
    dsimp [h, a]
    nlinarith only [h₂, h₃, htε, hε]
  refine ⟨h, a, hh, hsmall, ha, fun x => ?_, zero_field_minimizer_iff,
    landau_unique_ground_state hsq, fun x => ?_⟩
  · rw [(hasDerivAt_V h x).deriv, (hasDerivAt_V (-h) x).deriv,
      show x ^ 3 - x - h - (x ^ 3 - x - -h) = -(2 * h) by ring, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * h)]
    exact hsmall
  · rw [show -h = (-a) ^ 3 - (-a) by dsimp [h]; ring]
    exact landau_unique_ground_state (by simpa only [neg_sq] using hsq) x

end Landau

end

end DDF.Epistemics.ScientificModelsIdealizationAndApproximation
