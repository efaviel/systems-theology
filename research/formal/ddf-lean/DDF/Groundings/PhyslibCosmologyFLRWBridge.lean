import Physlib.Cosmology.FLRW.Basic
import Physlib.Cosmology.FLRW.DeSitter
import Physlib.Cosmology.FLRW.EnergyConditions
import DDF.Physics.PhysicalLawContingencyAndFineTuning
import DDF.Reality.GroundAndContingency

/-!
# FLRW histories, boundary data and vacuum energy

Sampling an expanding de Sitter scale factor at equal intervals gives an exact
discrete initial value problem. Two successive scale measurements recover the
cosmological constant in the empty-fluid family when the cadence and the speed
of light are fixed. The evolution equations themselves allow every positive
value of that constant and every positive initial scale.

The inverse problem changes when vacuum stress is allowed in the fluid. The
geometric cosmological constant and the vacuum contribution enter both
Friedmann equations through their sum. This gives a family of presentations
of one spacetime in which the strong energy condition on the specified fluid
varies. Throughout, the boundary scale is a normalization at a reference time.
-/

namespace DDF.Groundings.PhyslibCosmologyFLRWBridge

open Cosmology Cosmology.FLRW.FriedmannEquation Time
open DDF.Physics.PhysicalLawContingencyAndFineTuning
open DDF.Reality.GroundAndContingency

noncomputable section

/-- The recession velocity at fixed comoving separation is the official Hubble
parameter times proper separation at every interior time of an FLRW model. -/
theorem comoving_separation_derivative (U : FLRW) {t : Time} (ht : t ∈ U.I) (χ : ℝ) :
    HasDerivAt (fun s : ℝ => U.a ⟨s⟩ * χ)
      (hubbleConstant U.a t * (U.a t * χ)) t.val := by
  apply ((Time.hasDerivAt_mk_of_differentiableAt
    (U.differentiableAt_a ht)).mul_const χ).congr_deriv
  unfold hubbleConstant
  field_simp [U.a_ne_zero ht]

abbrev Positive := {x : ℝ // 0 < x}

/-- The positive sign chooses the expanding flat de Sitter branch. -/
def expandingModel (c : SpeedOfLight) (Λ x : Positive) : FLRW :=
  FLRW.deSitter x.val 1 Λ.val c x.property

/-- The constant expansion rate in the chosen time units. -/
def expansionRate (c : SpeedOfLight) (Λ : Positive) : ℝ :=
  Real.sqrt (Λ.val / 3) * (c : ℝ)

/-- The same solution has positive recession rate, fixed deceleration parameter
and an interval extending arbitrarily far into the past. -/
theorem expanding_vacuum_solution (G : ℝ) (c : SpeedOfLight) (Λ x : Positive) :
    let U := expandingModel c Λ x
    U.FriedmannSolution CosmicFluid.empty Λ.val G c ∧ ¬ BddBelow U.I ∧
      ∀ t, hubbleConstant U.a t = expansionRate c Λ ∧
        0 < hubbleConstant U.a t ∧ decelerationParameter U.a t = -1 := by
  intro U
  refine ⟨FLRW.friedmannSolution_deSitter G c Λ.property x.property (Or.inl rfl),
    FLRW.not_bddBelow_deSitter_I _ _ _ _ _, fun t => ?_⟩
  have rate : hubbleConstant U.a t = expansionRate c Λ := by
    change hubbleConstant (deSitterScaleFactor x.val 1 Λ.val c) t = expansionRate c Λ
    simpa only [expansionRate, one_mul] using
      (hubbleConstant_deSitterScaleFactor (σ := 1) (Λ := Λ.val) (c := c) x.property.ne' t)
  exact ⟨rate, rate ▸ mul_pos (Real.sqrt_pos.2 (by linarith [Λ.property])) c.val_pos,
    decelerationParameter_deSitterScaleFactor Λ.property x.property.ne' (Or.inl rfl) t⟩

/-- The exact flow over one sampling interval of length Δ. -/
def sampleStep (c : SpeedOfLight) (Δ : Positive) : Dynamics Unit Positive Positive :=
  fun _ Λ x => ⟨x.val * Real.exp (expansionRate c Λ * Δ.val),
    mul_pos x.property (Real.exp_pos _)⟩

/-- Positive scale at the nth sampling time, read directly from the FLRW model. -/
def scaleSample (c : SpeedOfLight) (Δ Λ x : Positive) (n : ℕ) : Positive :=
  let U := expandingModel c Λ x
  let t : Time := ⟨n * Δ.val⟩
  ⟨U.a t, U.a_pos t (Set.mem_univ _)⟩

/-- The exact sampled FLRW history is the unique solution of the DDF recurrence.
The step follows from addition of elapsed times in the exponential. -/
theorem solves_iff_scaleSample (c : SpeedOfLight) (Δ Λ x : Positive) (u : ℕ → Positive) :
    Solves (sampleStep c Δ) ⟨(), Λ, x⟩ u ↔ u = scaleSample c Δ Λ x := by
  have sampled : Solves (sampleStep c Δ) ⟨(), Λ, x⟩ (scaleSample c Δ Λ x) := by
    constructor
    · apply Subtype.ext
      simp [scaleSample, expandingModel, FLRW.deSitter, deSitterScaleFactor]
    · intro n
      apply Subtype.ext
      change x.val * Real.exp (1 * _ * (c : ℝ) * ((↑(n + 1) : ℝ) * Δ.val)) =
        (x.val * Real.exp (1 * _ * (c : ℝ) * (n * Δ.val))) *
          Real.exp (expansionRate c Λ * Δ.val)
      simp only [Nat.cast_add, Nat.cast_one, one_mul, expansionRate, add_mul, mul_add,
        Real.exp_add, mul_assoc]
  rw [solves_iff, (solves_iff _ _ _).mp sampled]

/-- Inverting the measured ratio cancels the unknown normalization at any epoch.
The square converts the recovered Hubble rate into the cosmological constant. -/
theorem recover_lambda_from_samples (c : SpeedOfLight) (Δ Λ x : Positive)
    {u : ℕ → Positive} (hu : Solves (sampleStep c Δ) ⟨(), Λ, x⟩ u) (n : ℕ) :
    3 * (Real.log ((u (n + 1)).val / (u n).val) / (Δ.val * (c : ℝ))) ^ 2 = Λ.val := by
  have step := congrArg Subtype.val (hu.2 n)
  change (u (n + 1)).val = (u n).val * Real.exp (expansionRate c Λ * Δ.val) at step
  have ratio : (u (n + 1)).val / (u n).val = Real.exp (expansionRate c Λ * Δ.val) :=
    (div_eq_iff (u n).property.ne').mpr (step.trans (mul_comm ..))
  rw [ratio, Real.log_exp]
  have cancel : expansionRate c Λ * Δ.val / (Δ.val * (c : ℝ)) = Real.sqrt (Λ.val / 3) := by
    unfold expansionRate
    field_simp [Δ.property.ne', c.val_ne_zero]
  rw [cancel, Real.sq_sqrt (by linarith [Λ.property])]
  ring

/-- Two initial observations identify both inputs in the empty-fluid family. -/
theorem identify_sampled_inputs (c : SpeedOfLight) (Δ : Positive) {Λ Μ x y : Positive}
    {u v : ℕ → Positive} (hu : Solves (sampleStep c Δ) ⟨(), Λ, x⟩ u)
    (hv : Solves (sampleStep c Δ) ⟨(), Μ, y⟩ v) (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) :
    Λ = Μ ∧ x = y := by
  have left := recover_lambda_from_samples c Δ Λ x hu 0
  have right := recover_lambda_from_samples c Δ Μ y hv 0
  rw [show 0 + 1 = 1 by rfl, h₁, h₀] at left
  exact ⟨Subtype.ext (left.symm.trans right), hu.1.symm.trans (h₀.trans hv.1)⟩

/-- Distinct allowed constants at a common boundary yield distinguishable FLRW
histories. The dynamics with this menu entail neither choice of constant. -/
theorem alternative_constants (c : SpeedOfLight) (Δ x : Positive)
    {menu : Set (Unit × Positive)} {Λ Μ : Positive}
    (hΛ : ((), Λ) ∈ menu) (hΜ : ((), Μ) ∈ menu) (hne : Λ ≠ Μ) :
    scaleSample c Δ Λ x ≠ scaleSample c Δ Μ x ∧
      ¬ EntailsInput (sampleStep c Δ) menu (fun p => p.setting = ((), Λ)) ∧
      ¬ EntailsInput (sampleStep c Δ) menu (fun p => p.setting = ((), Μ)) := by
  have alternatives := law_internal_incompleteness (sampleStep c Δ) hΛ hΜ
    (fun h => hne (congrArg Prod.snd h)) x
  refine ⟨fun same => hne ?_, alternatives.2.2⟩
  exact (identify_sampled_inputs c Δ ((solves_iff_scaleSample c Δ Λ x _).2 rfl)
    ((solves_iff_scaleSample c Δ Μ x _).2 rfl) (congrFun same 0) (congrFun same 1)).1

/-- Even a fixed constant leaves the reference scale free. All Hubble readings
agree, while the ratio of the two scale factors retains the boundary ratio. -/
theorem boundary_normalization (c : SpeedOfLight) (Δ Λ : Positive) {x y : Positive}
    (hne : x ≠ y) :
    ¬ EntailsInput (sampleStep c Δ) {((), Λ)} (fun p => p.boundary = x) ∧
      ∀ t, hubbleConstant (expandingModel c Λ x).a t =
            hubbleConstant (expandingModel c Λ y).a t ∧
        (expandingModel c Λ x).a t / (expandingModel c Λ y).a t = x.val / y.val := by
  refine ⟨(boundary_underdetermination (sampleStep c Δ) ((), Λ) hne).1, fun t => ?_⟩
  have hx := (expanding_vacuum_solution 0 c Λ x).2.2 t
  have hy := (expanding_vacuum_solution 0 c Λ y).2.2 t
  refine ⟨hx.1.trans hy.1.symm, ?_⟩
  change (x.val * Real.exp _) / (y.val * Real.exp _) = x.val / y.val
  rw [mul_div_mul_right _ _ (Real.exp_ne_zero _)]

/-- Fixing the normalization also leaves a physical boundary datum open.
The same flat vacuum equations allow opposite initial velocities with identical
initial scale. The corresponding scale histories are time reversals. -/
theorem opposite_initial_velocities (G : ℝ) (c : SpeedOfLight) (Λ x : Positive) :
    let U := expandingModel c Λ x
    let V := FLRW.deSitter x.val (-1) Λ.val c x.property
    U.FriedmannSolution CosmicFluid.empty Λ.val G c ∧
      V.FriedmannSolution CosmicFluid.empty Λ.val G c ∧
      U.a ⟨0⟩ = x.val ∧ V.a ⟨0⟩ = x.val ∧
      0 < ∂ₜ U.a ⟨0⟩ ∧ ∂ₜ V.a ⟨0⟩ = -(∂ₜ U.a ⟨0⟩) ∧
      ∀ t : Time, V.a t = U.a ⟨-t.val⟩ := by
  intro U V
  have hU := expanding_vacuum_solution G c Λ x
  have rising := (div_pos_iff_of_pos_right (U.a_pos ⟨0⟩ (Set.mem_univ _))).mp
    ((hU.2.2 ⟨0⟩).2.1)
  refine ⟨hU.1, FLRW.friedmannSolution_deSitter G c Λ.property x.property (Or.inr rfl),
    ?_, ?_, rising, ?_, fun t => ?_⟩
  · simp [U, expandingModel, FLRW.deSitter, deSitterScaleFactor]
  · simp [V, FLRW.deSitter, deSitterScaleFactor]
  · change ∂ₜ (deSitterScaleFactor x.val (-1) Λ.val c) ⟨0⟩ =
      -(∂ₜ (deSitterScaleFactor x.val 1 Λ.val c) ⟨0⟩)
    simp [deriv_deSitterScaleFactor]
  · simp [U, V, expandingModel, FLRW.deSitter, deSitterScaleFactor]

section Energy

/-- With nonpositive geometric Λ and a strong-energy fluid, a currently
expanding solution has a strict upper bound on every past lookback time.
The bound concerns the time interval and requires no endpoint in the model. -/
theorem lookback_bound_of_strong {U : FLRW} {F : CosmicFluid} {Λ G : ℝ} {c : SpeedOfLight}
    (sol : U.FriedmannSolution F Λ G c) (hΛ : Λ ≤ 0) (hG : 0 < G)
    (strong : ∀ t ∈ U.I, F.StrongEnergyCondition c t)
    {t₀ : Time} (ht₀ : t₀ ∈ U.I) (hH : 0 < hubbleConstant U.a t₀) :
    ∀ t ∈ U.I, t₀.val - t.val < 1 / hubbleConstant U.a t₀ := by
  have decel (s : Time) (hs : s ∈ U.I) : ∂ₜ (∂ₜ U.a) s ≤ 0 := by
    suffices bound : ∂ₜ (∂ₜ U.a) s / U.a s ≤ 0 by
      simpa only [zero_mul] using (div_le_iff₀ (U.a_pos s hs)).mp bound
    rw [show ∂ₜ (∂ₜ U.a) s / U.a s = _ from sol.secondOrder s hs]
    exact add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (strong s hs).2)
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hΛ (sq_nonneg _))
        (by norm_num))
  have rising : 0 < ∂ₜ U.a t₀ := (div_pos_iff_of_pos_right (U.a_pos t₀ ht₀)).mp hH
  intro t ht
  have bound := U.lt_of_mem_I_of_decelerating decel ht₀ rising ht
  rw [hubbleConstant, one_div_div]
  linarith

/-- Transfer any signed contribution s from geometric Λ into the fluid.
Both Friedmann equations are preserved pointwise on the original interval. -/
theorem transfer_vacuum_energy {U : FLRW} {F : CosmicFluid} {Λ G : ℝ} {c : SpeedOfLight}
    (sol : U.FriedmannSolution F Λ G c) (hG : G ≠ 0) (s : ℝ) :
    U.FriedmannSolution (F.addCosmologicalConstant s G c) (Λ - s) G c := by
  let d := cosmologicalConstantDensity s G c
  have balance : (8 * Real.pi * G / 3) * d = s * (c : ℝ) ^ 2 / 3 := by
    dsimp [d, cosmologicalConstantDensity]
    field_simp [Real.pi_ne_zero, hG]
  have pressure (p : ℝ) :
      3 * (p + cosmologicalConstantPressure s G c) / (c : ℝ) ^ 2 =
        3 * p / (c : ℝ) ^ 2 - 3 * d := by
    unfold cosmologicalConstantPressure
    dsimp only [d]
    field_simp [c.val_ne_zero]
    ring
  constructor
  · intro t ht
    apply (sol.firstOrder t ht).trans
    dsimp only [CosmicFluid.addCosmologicalConstant]
    change _ = (8 * Real.pi * G / 3) * (F.ρ t + d) - _ + _
    linear_combination -balance
  · intro t ht
    apply (sol.secondOrder t ht).trans
    dsimp only [CosmicFluid.addCosmologicalConstant]
    rw [pressure]
    change _ = -(4 * Real.pi * G / 3) * (F.ρ t + d + _) + _
    linear_combination -balance

/-- Nonnegative vacuum density saturates the dominant pressure bound.
Its active gravitational density is minus twice its mass density, so the
strong condition holds precisely at zero vacuum contribution. -/
theorem vacuum_energy_conditions {s G : ℝ} (hs : 0 ≤ s) (hG : 0 < G)
    (c : SpeedOfLight) (t : Time) :
    let F := CosmicFluid.empty.addCosmologicalConstant s G c
    F.DominantEnergyCondition c t ∧ F.WeakEnergyCondition c t ∧
      (F.StrongEnergyCondition c t ↔ s = 0) := by
  intro F
  let d := cosmologicalConstantDensity s G c
  have hd : 0 ≤ d := by dsimp [d, cosmologicalConstantDensity]; positivity
  have zero : d = 0 ↔ s = 0 := by
    simp [d, cosmologicalConstantDensity, Real.pi_ne_zero, hG.ne', c.val_ne_zero]
  have density : F.ρ t = d := by simp [F, CosmicFluid.empty, CosmicFluid.addCosmologicalConstant, d]
  have press : F.p t = -d * (c : ℝ) ^ 2 := by
    simp [F, CosmicFluid.empty, CosmicFluid.addCosmologicalConstant, cosmologicalConstantPressure, d]
  have scaled : F.p t / (c : ℝ) ^ 2 = -d := by
    rw [press, mul_div_cancel_right₀ _ (pow_ne_zero 2 c.val_ne_zero)]
  have dom : F.DominantEnergyCondition c t := by
    refine ⟨density ▸ hd, ?_⟩
    rw [press, density, abs_mul, abs_neg, abs_of_nonneg hd, abs_of_nonneg (sq_nonneg _)]
  refine ⟨dom, dom.weakEnergyCondition, ?_⟩
  rw [CosmicFluid.StrongEnergyCondition, density,
    show 3 * F.p t / (c : ℝ) ^ 2 = 3 * (F.p t / (c : ℝ) ^ 2) by ring, scaled, ← zero]
  constructor
  · rintro ⟨_, active⟩
    linarith
  · intro vanishes
    simp [vanishes]

/-- At a fixed geometric constant and boundary scale, both expanding solutions
are defined at every time and give opposite strong-energy verdicts. Adding vacuum
stress raises the Hubble rate while both fluids obey the dominant condition. -/
theorem strong_energy_alternatives (c : SpeedOfLight) (Λ x : Positive) {G : ℝ} (hG : 0 < G) :
    ∃ U V : FLRW, ∃ F K : CosmicFluid,
      U.I = Set.univ ∧ V.I = Set.univ ∧
      U.FriedmannSolution F Λ.val G c ∧ V.FriedmannSolution K Λ.val G c ∧
      U.a ⟨0⟩ = x.val ∧ V.a ⟨0⟩ = x.val ∧
      ∀ t, hubbleConstant U.a t < hubbleConstant V.a t ∧
        F.DominantEnergyCondition c t ∧ K.DominantEnergyCondition c t ∧
        F.StrongEnergyCondition c t ∧ ¬ K.StrongEnergyCondition c t := by
  let twice : Positive := ⟨Λ.val + Λ.val, add_pos Λ.property Λ.property⟩
  have base := expanding_vacuum_solution G c Λ x
  have extra := expanding_vacuum_solution G c twice x
  refine ⟨expandingModel c Λ x, expandingModel c twice x, CosmicFluid.empty,
    CosmicFluid.empty.addCosmologicalConstant Λ.val G c, rfl, rfl, base.1,
    ?_, ?_, ?_, fun t => ?_⟩
  · simpa [twice] using transfer_vacuum_energy extra.1 hG.ne' Λ.val
  · simp [expandingModel, FLRW.deSitter, deSitterScaleFactor]
  · simp [expandingModel, FLRW.deSitter, deSitterScaleFactor]
  · have energy := vacuum_energy_conditions Λ.property.le hG c t
    refine ⟨?_, ?_, energy.1, ?_, fun h => Λ.property.ne' (energy.2.2.mp h)⟩
    · rw [(base.2.2 t).1, (extra.2.2 t).1]
      apply mul_lt_mul_of_pos_right _ c.val_pos
      apply Real.sqrt_lt_sqrt (by linarith [Λ.property])
      dsimp [twice]
      linarith [Λ.property]
    · simp [CosmicFluid.DominantEnergyCondition, CosmicFluid.empty]
    · simp [CosmicFluid.StrongEnergyCondition, CosmicFluid.empty]

end Energy

section Grounding

/-- Each world assigns part of a fixed total Λ to vacuum stress. An entity is
a property of the named fluid. The designated world puts all of Λ in geometry.
The sustaining relation is an independent input to the interpretation. -/
def vacuumSplitFrame (Λ : Positive) (G : ℝ) (c : SpeedOfLight)
    (sustains : Set CosmicFluid → Set CosmicFluid → Prop) :
    GroundingFrame (Set.Icc 0 Λ.val) (Set CosmicFluid) where
  actual := ⟨0, le_rfl, Λ.property.le⟩
  existsAt s regime := CosmicFluid.empty.addCosmologicalConstant s.val G c ∈ regime
  sustains := sustains

/-- Every admissible split solves the equations on the very same geometry.
Universal accessibility nevertheless makes the strong condition on the named
fluid contingent, for every interpretation of the sustaining relation. -/
theorem same_geometry_contingent_strong (Λ x : Positive) {G : ℝ} (hG : 0 < G)
    (c : SpeedOfLight) (sustains : Set CosmicFluid → Set CosmicFluid → Prop) :
    let U := expandingModel c Λ x
    let frame := vacuumSplitFrame Λ G c sustains
    (∀ s : Set.Icc 0 Λ.val,
      U.FriedmannSolution (CosmicFluid.empty.addCosmologicalConstant s.val G c)
        (Λ.val - s.val) G c) ∧
      contingentAt (DDF.Foundations.ModalAndOntology.KripkeFrame.universal _) frame frame.actual
        {F | ∀ t, F.StrongEnergyCondition c t} := by
  intro U frame
  refine ⟨fun s => transfer_vacuum_energy (expanding_vacuum_solution G c Λ x).1 hG.ne' s.val,
    (contingent_iff_universal_contingentAt frame _).mp ?_⟩
  refine ⟨fun t => (vacuum_energy_conditions (s := 0) le_rfl hG c t).2.2.mpr rfl,
    ⟨Λ.val, Λ.property.le, le_rfl⟩, fun strong => ?_⟩
  exact Λ.property.ne' ((vacuum_energy_conditions Λ.property.le hG c ⟨0⟩).2.2.mp (strong ⟨0⟩))

end Grounding

end

end DDF.Groundings.PhyslibCosmologyFLRWBridge
