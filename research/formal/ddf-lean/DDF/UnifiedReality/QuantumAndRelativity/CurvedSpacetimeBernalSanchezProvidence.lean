/-
Copyright (c) 2026 The PaperLib contributors and the DDF contributors.
Discipline: Systems Theology | Elijah Faviel
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0

The curve, Cauchy level, splitting, and punctured domain of dependence
arguments adapt the mathematical constructions in PaperLib's
BernalSanchezSplitting, TemporalSplitting, CauchyHorizonGenerator and
ProductSpacetime. The estimates below use Mathlib's distance, derivatives,
topological limits and integrals directly.
-/
import DDF.UnifiedReality.QuantumAndRelativity.RelativisticProvidenceAndEternity
import DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons
import DDF.DeepReality.BGVGeodesicIncompleteness
import DDF.Meta.KernelHygieneAndVacuityAudit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cauchy Clocks and Causal Response on Orthogonal Splits (Curved-Spacetime Providence)

Time comes first in event coordinates. A spatial track parametrized by coordinate
time obeys the local light-speed bound on every subinterval. Integrating the
lapse *along the track* allows it to vary with position. On a smooth spatial
slice the differential version acts on the actual velocity and metric quadratic
form. Completeness rules out a missing spatial endpoint at finite coordinate time.
The optical-time construction supplies separating smooth clocks on complete normed
slices. A smooth change of spatial coordinate also transports this result to
spatially dependent light speeds. The compact circle and the inseparable
pseudometric pair exhibit two limits of the general hypotheses.

## For Mathematical & Formal-Methods Researchers
Extending flat Minkowski providence into curved Lorentzian geometry via
Bernal-Sanchez orthogonal temporal splittings (`CurvedSplitSpacetime`,
`CausalTrack`, `ChronologicalLt`, `causalPast`, `causalFuture`), this module
proves path-integrated light-cone bounds for spatially varying lapse and metric
quadratic forms, establishes global hyperbolicity (`inhomogeneous_globally_hyperbolic`,
`inhomogeneous_riemannian_curve_reachable`) from completeness of spatial slices,
constructs smooth separating optical-time Cauchy clocks transported across
smooth spatial diffeomorphisms, and certifies exact boundary failure modes via
compact-circle and inseparable-pseudometric counterexamples alongside
past-inextendible Cauchy horizon generators (`horizonGenerator_null`,
`past_inextendible_horizon_generator`). All results are bundled into a
monomorphic master theorem with verified `ConstraintTransfer` bridges and
kernel-hygiene audit.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
demonstrates that the harmony between classical eternity, causal integrity, and
providential responsiveness survives the transition from flat special relativity
to curved, inhomogeneous general-relativistic spacetimes. Even when gravity
bends light cones and local lapse rates vary across space, globally hyperbolic
Bernal-Sanchez splittings supply coherent global Cauchy time functions without
requiring an absolute Newtonian clock, while horizon-generator theorems mark
precisely where causal predictability ends when global hyperbolicity fails.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Ecclesiastes 3:15** (*"God seeks what has been driven away"*): Resonates with
  globally hyperbolic Cauchy foliations and complete causal diamonds, preserving
  coherent temporal order across curved spacetime without losing boundary events.
- **Isaiah 55:8-9** (*"my ways higher than your ways"*): Resonates with the
  optical-time Cauchy clock and inhomogeneous light-speed transport theorems,
  distinguishing local curved-space horizons from global providential order.
- **Psalm 139:1-12** (*"even there your hand shall lead me"*): Resonates with
  `inhomogeneous_globally_hyperbolic`, where every point across inhomogeneous
  curved geometry remains integrated within one well-posed causal structure.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.CurvedSpacetimeBernalSanchezProvidence

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff NNReal
open DDF.Reality.TypedBridgeConstitution
open DDF.Theology.PrayerPetitionAndProvidentialInteraction

noncomputable section

structure CurvedSplitSpacetime (X : Type*) [PseudoMetricSpace X] where
  lapse : ℝ × X → ℝ
  scale : ℝ → ℝ
  lapseMin : ℝ
  lapseMax : ℝ
  min_pos : 0 < lapseMin
  lower : ∀ p, lapseMin ≤ lapse p
  upper : ∀ p, lapse p ≤ lapseMax
  scale_pos : ∀ t, 0 < scale t
  lapse_cont : Continuous lapse
  scale_smooth : ContDiff ℝ ∞ scale

variable {X : Type*} [PseudoMetricSpace X]
variable (G : CurvedSplitSpacetime X)

def lightSpeed (p : ℝ × X) : ℝ := G.lapse p / G.scale p.1

theorem lightSpeed_pos (p : ℝ × X) : 0 < lightSpeed G p :=
  div_pos (G.min_pos.trans_le (G.lower p)) (G.scale_pos _)

theorem lightSpeed_continuous : Continuous (lightSpeed G) :=
  G.lapse_cont.div (G.scale_smooth.continuous.comp continuous_fst) fun p => (G.scale_pos p.1).ne'

/-- The metric formulation also covers locally absolutely continuous causal tracks. -/
structure CausalTrack (k : ℝ) (x : ℝ → X) (s t : ℝ) : Prop where
  future : s < t
  continuousOn : ContinuousOn x (Icc s t)
  travel : ∀ u v, s ≤ u → u ≤ v → v ≤ t →
    dist (x u) (x v) ≤ k * ∫ z in u..v, lightSpeed G (z, x z)

/-- Finite concatenation, with the diagonal included. -/
inductive Travel (k : ℝ) : ℝ × X → ℝ × X → Prop
  | refl (p) : Travel k p p
  | arc {s t x} (h : CausalTrack G k x s t) : Travel k (s, x s) (t, x t)
  | trans {p q r} : Travel k p q → Travel k q r → Travel k p r

abbrev CurvedCausalLe := Travel G 1

def ChronologicalLt (p q : ℝ × X) : Prop :=
  ∃ k : ℝ, 0 < k ∧ k < 1 ∧ Travel G k p q ∧ p ≠ q

def causalPast (p : ℝ × X) := {q | CurvedCausalLe G q p}
def causalFuture (p : ℝ × X) := {q | CurvedCausalLe G p q}
def chronologicalPast (p : ℝ × X) := {q | ChronologicalLt G q p}
def chronologicalFuture (p : ℝ × X) := {q | ChronologicalLt G p q}

variable {G}

theorem travel_time {k : ℝ} {p q : ℝ × X} (h : Travel G k p q) :
    p = q ∨ p.1 < q.1 := by
  induction h with
  | refl => exact Or.inl rfl
  | arc h => exact Or.inr h.future
  | trans _ _ ih jk =>
    rcases ih with rfl | a
    · exact jk
    rcases jk with rfl | b
    · exact Or.inr a
    exact Or.inr (a.trans b)

theorem curvedCausalLe_antisymm {p q : ℝ × X}
    (hp : CurvedCausalLe G p q) (hq : CurvedCausalLe G q p) : p = q := by
  rcases travel_time hp with eq | a
  · exact eq
  rcases travel_time hq with eq | b
  · exact eq.symm
  exact (lt_asymm a b).elim

/-- Each choice of metric has its own order on the same underlying product. -/
@[instance_reducible] def causalPartialOrder (G : CurvedSplitSpacetime X) : PartialOrder (ℝ × X) where
  le := CurvedCausalLe G
  le_refl := Travel.refl
  le_trans _ _ _ := Travel.trans
  le_antisymm _ _ := curvedCausalLe_antisymm

theorem vertical_causal (G : CurvedSplitSpacetime X) (x : X) {s t : ℝ} (hst : s < t) :
    CurvedCausalLe G (s, x) (t, x) := by
  apply Travel.arc (x := fun _ => x)
  refine ⟨hst, continuousOn_const, fun u v _ huv _ => ?_⟩
  simpa using intervalIntegral.integral_nonneg_of_forall huv
    (fun z => (lightSpeed_pos G (z, x)).le)

/-- No reparametrization can restore an endpoint missing from the image manifold. -/
structure IsFutureCausalCurve (G : CurvedSplitSpacetime X) (γ : ℝ → ℝ × X) : Prop where
  continuous : Continuous γ
  time_strict : StrictMono fun r => (γ r).1
  reachable : ∀ ⦃r s⦄, r < s → CurvedCausalLe G (γ r) (γ s)

structure Inextendible (G : CurvedSplitSpacetime X) (γ : ℝ → ℝ × X) : Prop
    extends IsFutureCausalCurve G γ where
  noFutureEndpoint : ¬ ∃ p, Tendsto γ atTop (𝓝 p)
  noPastEndpoint : ¬ ∃ p, Tendsto γ atBot (𝓝 p)

theorem vertical_inextendible (G : CurvedSplitSpacetime X) (x : X) :
    Inextendible G (fun t => (t, x)) where
  continuous := continuous_id.prodMk continuous_const
  time_strict := strictMono_id
  reachable := fun {_ _} h => vertical_causal G x h
  noFutureEndpoint := by
    rintro ⟨p, hp⟩
    exact not_tendsto_atTop_of_tendsto_nhds (continuous_fst.continuousAt.tendsto.comp hp)
      (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  noPastEndpoint := by
    rintro ⟨p, hp⟩
    exact not_tendsto_atBot_of_tendsto_nhds (continuous_fst.continuousAt.tendsto.comp hp)
      (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot)

def Acausal (G : CurvedSplitSpacetime X) (S : Set (ℝ × X)) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S → CurvedCausalLe G p q → p = q

structure CauchySurface (G : CurvedSplitSpacetime X) (S : Set (ℝ × X)) : Prop where
  acausal : Acausal G S
  intersects : ∀ γ, Inextendible G γ → ∃! r, γ r ∈ S

structure CauchyTime (G : CurvedSplitSpacetime X) (T : ℝ × X → ℝ) : Prop where
  continuous : Continuous T
  strict : ∀ ⦃p q⦄, CurvedCausalLe G p q → p ≠ q → T p < T q
  ends : ∀ γ, Inextendible G γ →
    Tendsto (T ∘ γ) atTop atTop ∧ Tendsto (T ∘ γ) atBot atBot

theorem cauchy_level {T : ℝ × X → ℝ} (h : CauchyTime G T) (c : ℝ) :
    CauchySurface G (T ⁻¹' {c}) := by
  constructor
  · intro p hp q hq edge
    by_contra ne
    exact (h.strict edge ne).ne ((show T p = c from hp).trans (show T q = c from hq).symm)
  · intro γ hγ
    have mono : StrictMono (T ∘ γ) := fun _ _ hab =>
      h.strict (hγ.reachable hab) fun eq => (hγ.time_strict hab).ne (congrArg Prod.fst eq)
    obtain ⟨top, bot⟩ := h.ends γ hγ
    obtain ⟨r, hr⟩ := (h.continuous.comp hγ.continuous).surjective top bot c
    exact ⟨r, hr, fun s hs => mono.injective ((show (T ∘ γ) s = c from hs).trans hr.symm)⟩

private theorem fibre_mono {T : ℝ × X → ℝ} (h : CauchyTime G T) (x : X) :
    StrictMono fun r => T (r, x) := fun _ _ hab =>
  h.strict (vertical_causal G x hab) fun eq => hab.ne (congrArg Prod.fst eq)

private def fibreOrderIso {T : ℝ × X → ℝ} (h : CauchyTime G T) (x : X) : ℝ ≃o ℝ :=
  (fibre_mono h x).orderIsoOfSurjective _ <| by
    obtain ⟨top, bot⟩ := h.ends _ (vertical_inextendible G x)
    exact (h.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))).surjective top bot

/-- Invert the clock on each vertical timelike line. Joint continuity follows by
bracketing the inverse between two fixed coordinate times. -/
def clockHomeomorph {T : ℝ × X → ℝ} (h : CauchyTime G T) : (ℝ × X) ≃ₜ (ℝ × X) where
  toFun p := (T p, p.2)
  invFun q := ((fibreOrderIso h q.2).symm q.1, q.2)
  left_inv p := Prod.ext ((fibreOrderIso h p.2).symm_apply_apply p.1) rfl
  right_inv q := Prod.ext ((fibreOrderIso h q.2).apply_symm_apply q.1) rfl
  continuous_toFun := h.continuous.prodMk continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk (continuous_iff_continuousAt.mpr fun q => tendsto_order.mpr ⟨?_, ?_⟩)
      continuous_snd
    · intro a ha
      have ha' : T (a, q.2) < q.1 := (fibreOrderIso h q.2).lt_symm_apply.mp ha
      have hc : Continuous (fun z : ℝ × X => T (a, z.2)) :=
        h.continuous.comp (continuous_const.prodMk continuous_snd)
      filter_upwards [hc.continuousAt.eventually_lt continuous_fst.continuousAt ha'] with z hz
      exact (fibreOrderIso h z.2).lt_symm_apply.mpr hz
    · intro b hb
      have hb' : q.1 < T (b, q.2) := (fibreOrderIso h q.2).symm_apply_lt.mp hb
      have hc : Continuous (fun z : ℝ × X => T (b, z.2)) :=
        h.continuous.comp (continuous_const.prodMk continuous_snd)
      filter_upwards [continuous_fst.continuousAt.eventually_lt hc.continuousAt hb'] with z hz
      exact (fibreOrderIso h z.2).symm_apply_lt.mpr hz

def levelHomeomorph {T : ℝ × X → ℝ} (h : CauchyTime G T) (c : ℝ) :
    X ≃ₜ {p : ℝ × X // T p = c} where
  toFun x := ⟨(clockHomeomorph h).symm (c, x), (fibreOrderIso h x).apply_symm_apply c⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext ((fibreOrderIso h p.val.2).symm_apply_eq.mpr p.property.symm) rfl
  continuous_toFun := ((clockHomeomorph h).symm.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

/-- Local product charts witness codimension one even when the spatial slice
requires several manifold charts of its own. -/
structure AcausalHypersurface (G : CurvedSplitSpacetime X) (S : Set (ℝ × X)) : Prop where
  acausal : Acausal G S
  localSlice : ∀ p ∈ S, ∃ F : OpenPartialHomeomorph (ℝ × X) (ℝ × X), p ∈ F.source ∧
    ∀ q ∈ F.source, q ∈ S ↔ (F q).1 = (F p).1

theorem cauchy_level_hypersurface {T : ℝ × X → ℝ} (h : CauchyTime G T) (c : ℝ) :
    AcausalHypersurface G (T ⁻¹' {c}) where
  acausal := (cauchy_level h c).acausal
  localSlice p hp := by
    refine ⟨(clockHomeomorph h).toOpenPartialHomeomorph, Set.mem_univ _, fun q _ => ?_⟩
    change T q = c ↔ T q = T p
    rw [show T p = c from hp]

/-- Geroch's topological splitting along the vertical coordinate-time fibers.
The first coordinate is the Cauchy clock, and the second is the point on the
same vertical line at level zero. This homeomorphism uses only clock continuity
and order. A metric-orthogonal diffeomorphism along the gradient needs further data. -/
def cauchySplitting {T : ℝ × X → ℝ} (h : CauchyTime G T) :
    (ℝ × X) ≃ₜ ℝ × {p : ℝ × X // T p = 0} :=
  (clockHomeomorph h).trans ((Homeomorph.refl ℝ).prodCongr (levelHomeomorph h 0))

theorem bernal_sanchez_split_cauchy_duality {T : ℝ × X → ℝ} (h : CauchyTime G T) :
    ∃ F : (ℝ × X) ≃ₜ ℝ × {p : ℝ × X // T p = 0},
      (∀ p, (F p).1 = T p) ∧ (∀ c, CauchySurface G (T ⁻¹' {c})) ∧
      ∀ p q, CurvedCausalLe G p q → p ≠ q → T p < T q :=
  ⟨cauchySplitting h, fun _ => rfl, cauchy_level h, fun _ _ edge ne => h.strict edge ne⟩

/-- At areal radius 2m + r the Schwarzschild lapse equals
sqrt(r / (2m + r)). Its limit at zero rules out a uniform positive lower
lapse bound on the full exterior. -/
theorem schwarzschild_exterior_uniform_lapse_obstruction (G : CurvedSplitSpacetime X)
    {m : ℝ} (hm : 0 < m) (points : ℝ → ℝ × X) :
    ¬ ∀ r > 0, G.lapse (points r) = Real.sqrt (r / (2 * m + r)) := by
  intro value
  have cont : ContinuousAt (fun r : ℝ => Real.sqrt (r / (2 * m + r))) 0 :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_id.div (continuousAt_const.add continuousAt_id)
      (by change 2 * m + 0 ≠ 0; positivity))
  have zero : Tendsto (fun r : ℝ => Real.sqrt (r / (2 * m + r))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div, Real.sqrt_zero] using cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply G.min_pos.not_ge
  apply ge_of_tendsto zero
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← value r hr]
  exact G.lower _

/-! ## Endpoint estimates and the smooth tangent cone -/

def speedBudget (G : CurvedSplitSpacetime X) (t : ℝ) : ℝ :=
  ∫ s in 0..t, G.lapseMax / G.scale s

private theorem maxSpeed_cont (G : CurvedSplitSpacetime X) :
    Continuous fun s => G.lapseMax / G.scale s :=
  continuous_const.div G.scale_smooth.continuous fun s => (G.scale_pos s).ne'

theorem speedBudget_continuous (G : CurvedSplitSpacetime X) : Continuous (speedBudget G) :=
  (intervalIntegral.differentiable_integral_of_continuous (maxSpeed_cont G)).continuous

theorem causal_distance_budget {p q : ℝ × X} (h : CurvedCausalLe G p q) :
    dist p.2 q.2 ≤ speedBudget G q.1 - speedBudget G p.1 := by
  induction h with
  | refl => simp
  | @arc s t x h =>
    have hc : ContinuousOn (fun z => lightSpeed G (z, x z)) (Icc s t) :=
      (lightSpeed_continuous G).comp_continuousOn (continuousOn_id.prodMk h.continuousOn)
    have hb := intervalIntegral.integral_mono_on (μ := volume) h.future.le
      (hc.intervalIntegrable_of_Icc h.future.le) ((maxSpeed_cont G).intervalIntegrable s t)
      (fun z _ => div_le_div_of_nonneg_right (G.upper (z, x z)) (G.scale_pos z).le)
    rw [speedBudget, speedBudget, intervalIntegral.integral_interval_sub_left
      ((maxSpeed_cont G).intervalIntegrable _ _) ((maxSpeed_cont G).intervalIntegrable _ _)]
    exact (by simpa using h.travel s t le_rfl h.future.le le_rfl :
      dist (x s) (x t) ≤ ∫ z in s..t, lightSpeed G (z, x z)).trans hb
  | @trans p q r _ _ ih jk =>
    exact (dist_triangle p.2 q.2 r.2).trans (by linarith only [ih, jk])

/-- A finite limiting coordinate time forces a spatial endpoint on a complete slice. -/
theorem endpoint_of_time_limit [CompleteSpace X] {γ : ℝ → ℝ × X}
    (edges : ∀ ⦃s t⦄, s < t → CurvedCausalLe G (γ s) (γ t))
    {l : Filter ℝ} [l.NeBot] {b : ℝ} (hb : Tendsto (fun s => (γ s).1) l (𝓝 b)) :
    ∃ x, Tendsto γ l (𝓝 (b, x)) := by
  let f := fun s => speedBudget G (γ s).1
  have hf : Tendsto f l (𝓝 (speedBudget G b)) := (speedBudget_continuous G).continuousAt.tendsto.comp hb
  have bound (s t : ℝ) : dist (γ s).2 (γ t).2 ≤ dist (f s) (f t) := by
    rcases lt_trichotomy s t with h | rfl | h
    · exact (causal_distance_budget (edges h)).trans (by rw [Real.dist_eq, abs_sub_comm]; exact le_abs_self _)
    · simp
    · rw [dist_comm, dist_comm (f s)]
      exact (causal_distance_budget (edges h)).trans (by rw [Real.dist_eq, abs_sub_comm]; exact le_abs_self _)
  have cauchy : Cauchy (map (fun s => (γ s).2) l) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    let U := {s | dist (f s) (speedBudget G b) < ε / 2}
    have hU : U ∈ l := (Metric.tendsto_nhds.mp hf) _ (half_pos hε)
    refine ⟨(fun s => (γ s).2) '' U, image_mem_map hU, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    apply (bound s t).trans_lt <| (dist_triangle_right (f s) (f t) (speedBudget G b)).trans_lt ?_
    exact (add_lt_add (show dist (f s) (speedBudget G b) < ε / 2 from hs)
      (show dist (f t) (speedBudget G b) < ε / 2 from ht)).trans_eq (add_halves ε)
  obtain ⟨x, hx⟩ := cauchy_map_iff_exists_tendsto.mp cauchy
  exact ⟨x, hb.prodMk_nhds hx⟩

theorem coordinate_cauchy_time (G : CurvedSplitSpacetime X) [CompleteSpace X] :
    CauchyTime G Prod.fst where
  continuous := continuous_fst
  strict := fun {_ _} edge ne => (travel_time edge).resolve_left ne
  ends γ hγ := by
    constructor
    · apply (tendsto_atTop_of_monotone hγ.time_strict.monotone).resolve_right
      rintro ⟨b, hb⟩
      obtain ⟨x, hx⟩ := endpoint_of_time_limit hγ.reachable hb
      exact hγ.noFutureEndpoint ⟨(b, x), hx⟩
    · apply (tendsto_atBot_of_monotone hγ.time_strict.monotone).resolve_right
      rintro ⟨b, hb⟩
      obtain ⟨x, hx⟩ := endpoint_of_time_limit hγ.reachable hb
      exact hγ.noPastEndpoint ⟨(b, x), hx⟩

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (g : CurvedSplitSpacetime E)

/-- Squared Lorentzian length in a normed spatial chart. An inner product
induces the spatial norm in the Riemannian examples. -/
def intervalForm (p v : ℝ × E) : ℝ := (g.scale p.1 * ‖v.2‖) ^ 2 - (g.lapse p * v.1) ^ 2

omit [NormedSpace ℝ E] in
theorem causal_tangent_iff (p : ℝ × E) (v : E) :
    intervalForm g p (1, v) ≤ 0 ↔ ‖v‖ ≤ lightSpeed g p := by
  rw [intervalForm, lightSpeed, le_div_iff₀ (g.scale_pos _)]
  simp only [mul_one, sub_nonpos]
  rw [sq_le_sq₀ (mul_nonneg (g.scale_pos _).le (norm_nonneg _))
    (g.min_pos.trans_le (g.lower _)).le, mul_comm]

/-- Finite piecewise differentiable tracks, with a continuous velocity on each piece. -/
inductive PiecewiseC1Causal (x : ℝ → E) : ℝ → ℝ → Prop
  | piece {s t : ℝ} (future : s < t) (v : ℝ → E)
      (regular : ContinuousOn v (Icc s t))
      (velocity : ∀ u ∈ Icc s t, HasDerivWithinAt x (v u) (Icc s t) u)
      (cone : ∀ u ∈ Icc s t, intervalForm g (u, x u) (1, v u) ≤ 0) :
      PiecewiseC1Causal x s t
  | join {s t u} : PiecewiseC1Causal x s t → PiecewiseC1Causal x t u → PiecewiseC1Causal x s u

theorem piecewiseC1_reachable [CompleteSpace E] {x : ℝ → E} {s t : ℝ}
    (h : PiecewiseC1Causal g x s t) : CurvedCausalLe g (s, x s) (t, x t) := by
  induction h with
  | @piece s t hst v regular velocity cone =>
    apply Travel.arc
    have hc : ContinuousOn x (Icc s t) := fun u hu => (velocity u hu).continuousWithinAt
    refine ⟨hst, hc, fun a b hsa hab hbt => ?_⟩
    have sub := Icc_subset_Icc hsa hbt
    have hv := (regular.mono sub).intervalIntegrable_of_Icc (μ := volume) hab
    have hs := (lightSpeed_continuous g).comp_continuousOn (continuousOn_id.prodMk (hc.mono sub))
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc.mono sub)
      (fun u hu => (velocity u (sub (mem_Icc_of_Ioo hu))).hasDerivAt
        (Icc_mem_nhds (hsa.trans_lt hu.1) (hu.2.trans_le hbt))) hv
    rw [one_mul, dist_comm, dist_eq_norm_sub, ← hi]
    exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab hv.norm (hs.intervalIntegrable_of_Icc hab)
        fun u hu => (causal_tangent_iff g _ _).mp (cone u (sub hu)))
  | join _ _ ih jk => exact ih.trans jk

/-- A finite partition on each compact interval allows corners with distinct
one-sided velocities. The travel estimate gives continuity of the whole curve. -/
theorem piecewiseC1_future_curve [CompleteSpace E] {x : ℝ → E}
    (pieces : ∀ ⦃s t : ℝ⦄, s < t → PiecewiseC1Causal g x s t) :
    IsFutureCausalCurve g (fun s => (s, x s)) := by
  have edges : ∀ ⦃s t : ℝ⦄, s < t → CurvedCausalLe g (s, x s) (t, x t) :=
    fun {_ _} h => piecewiseC1_reachable g (pieces h)
  refine ⟨continuous_iff_continuousAt.mpr (fun s => ?_), strictMono_id, edges⟩
  obtain ⟨c, hc⟩ := endpoint_of_time_limit (γ := fun t => (t, x t)) edges (l := 𝓝 s) (b := s) tendsto_id
  have at_s := tendsto_nhds_unique (tendsto_pure_nhds (fun t => (t, x t)) s)
    (hc.mono_left (pure_le_nhds s))
  change Tendsto (fun t => (t, x t)) (𝓝 s) (𝓝 (s, x s))
  rw [at_s]
  exact hc

/-- The differential is pointwise positive on the normalized future cone,
including null directions. In finite dimension the closed velocity ball is
compact, so positivity has a uniform margin at each event. In a non-reflexive
Banach space the infimum on that ball can be zero. The results below use the
stated pointwise condition. -/
structure IsCauchyTemporal (T : ℝ × E → ℝ) : Prop extends CauchyTime g T where
  smooth : ContDiff ℝ ∞ T
  temporal : ∀ p v, ‖v‖ ≤ lightSpeed g p →
    0 < deriv (fun r : ℝ => T (p.1 + r, p.2 + r • v)) 0

theorem coordinate_temporal [CompleteSpace E] : IsCauchyTemporal g Prod.fst where
  toCauchyTime := coordinate_cauchy_time _
  smooth := contDiff_fst
  temporal p _ _ := by simp

end Smooth

/-! ## The orthogonal metric on a Riemannian spatial manifold -/

section RiemannianSlices

open Bundle Manifold
open scoped Bundle Manifold ENNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H) [ChartedSpace H X]
variable [RiemannianBundle (fun x : X => TangentSpace I x)]

/-- Polarized split metric on the actual tangent spaces of a Riemannian spatial slice. -/
def splitMetric (G : CurvedSplitSpacetime X) (p : ℝ × X)
    (v w : ℝ × TangentSpace I p.2) : ℝ :=
  G.scale p.1 ^ 2 * inner ℝ v.2 w.2 - G.lapse p ^ 2 * v.1 * w.1

theorem splitMetric_nondegenerate (G : CurvedSplitSpacetime X) (p : ℝ × X)
    (v : ℝ × TangentSpace I p.2) (radical : ∀ w, splitMetric I G p v w = 0) : v = 0 := by
  have lapse := (G.min_pos.trans_le (G.lower p)).ne'
  have time := radical (1, 0)
  simp [splitMetric, lapse] at time
  have space := radical (0, v.2)
  simp [splitMetric, (G.scale_pos p.1).ne'] at space
  exact Prod.ext time space

/-- A manifold velocity bound implies the integrated metric bound on every
subinterval by the Riemannian distance/length inequality. -/
theorem riemannian_curve_reachable [IsRiemannianManifold I X]
    (G : CurvedSplitSpacetime X) {x : ℝ → X} {a b : ℝ} (hab : a < b)
    (smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 x (Icc a b))
    (causal : ∀ s ∈ Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) I x s 1‖ ≤ lightSpeed G (s, x s)) :
    CurvedCausalLe G (a, x a) (b, x b) := by
  apply Travel.arc
  refine ⟨hab, smooth.continuousOn, fun s t has hst htb => ?_⟩
  have sub := Icc_subset_Icc has htb
  have distBound := riemannianEDist_le_pathELength (smooth.mono sub) rfl rfl hst
  rw [← IsRiemannianManifold.out, pathELength_eq_lintegral_mfderiv_Icc] at distBound
  have hc : ContinuousOn (fun u => lightSpeed G (u, x u)) (Icc s t) :=
    (lightSpeed_continuous G).comp_continuousOn (continuousOn_id.prodMk (smooth.continuousOn.mono sub))
  have pos := intervalIntegral.integral_nonneg_of_forall (μ := volume) hst (fun u => (lightSpeed_pos G (u, x u)).le)
  rw [one_mul]
  apply (ENNReal.ofReal_le_ofReal_iff pos).mp
  rw [← edist_dist, intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
      (Eventually.of_forall (fun u => (lightSpeed_pos G (u, x u)).le))]
  apply distBound.trans
  apply setLIntegral_mono' measurableSet_Icc
  intro u hu
  exact (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal (causal u (sub hu)))

/-- Smoothness and temporal differential on a charted spatial manifold. -/
structure ManifoldCauchyTemporal (G : CurvedSplitSpacetime X) (T : ℝ × X → ℝ) : Prop
    extends CauchyTime G T where
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ T
  differential_pos : ∀ (p : ℝ × X) (v : TangentSpace I p.2), ‖v‖ ≤ lightSpeed G p →
    0 < NormedSpace.fromTangentSpace (T p) (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) T p (1, v))

theorem manifold_coordinate_temporal [CompleteSpace X] : ManifoldCauchyTemporal I G Prod.fst where
  toCauchyTime := coordinate_cauchy_time G
  smooth := contMDiff_fst
  differential_pos p v _ := by rw [mfderiv_fst]; exact zero_lt_one

/-- A smooth manifold Cauchy clock gives a Geroch-level topological product
along vertical time fibers. Constructing a metric-orthogonal diffeomorphism
would require a separate construction using the gradient flow. -/
theorem manifold_temporal_splitting {T : ℝ × X → ℝ} (h : ManifoldCauchyTemporal I G T) :
    ∃ F : (ℝ × X) ≃ₜ ℝ × {p : ℝ × X // T p = 0},
      (∀ p, (F p).1 = T p) ∧ ∀ c, CauchySurface G (T ⁻¹' {c}) := by
  obtain ⟨F, slices, cauchy, _⟩ := bernal_sanchez_split_cauchy_duality h.toCauchyTime
  exact ⟨F, slices, cauchy⟩

end RiemannianSlices

/-! ## Schwarzschild radial exterior in proper distance and tortoise coordinates

Write the areal radius as (2m+r). The cutoff at (r=d>0) gives a uniform
lower lapse bound. The constant continuation below it serves only to give
proper distance a global inverse. The exterior line element is evaluated
on the open physical patch (r>d).
-/

private def cutoffLapse (m d r : ℝ) := Real.sqrt (max d r / (2 * m + max d r))

private theorem cutoffLapse_bounds {m d : ℝ} (hm : 0 < m) (hd : 0 < d) (r : ℝ) :
    Real.sqrt (d / (2 * m + d)) ≤ cutoffLapse m d r ∧ cutoffLapse m d r ≤ 1 := by
  have hmax : 0 < max d r := hd.trans_le (le_max_left ..)
  constructor
  · apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg hm.le (sub_nonneg.mpr (le_max_left d r))]
  · apply Real.sqrt_le_one.mpr
    apply (div_le_one (by positivity)).mpr
    linarith

private theorem cutoffLapse_pos {m d : ℝ} (hm : 0 < m) (hd : 0 < d) (r : ℝ) : 0 < cutoffLapse m d r :=
  (Real.sqrt_pos.mpr (div_pos hd (by positivity))).trans_le (cutoffLapse_bounds hm hd r).1

private theorem cutoffLapse_cont {m d : ℝ} (hm : 0 < m) (hd : 0 < d) : Continuous (cutoffLapse m d) := by
  have h : Continuous (fun r : ℝ => max d r) := continuous_const.max continuous_id
  exact Real.continuous_sqrt.comp <| h.div (continuous_const.add h) (fun r =>
    (add_pos (mul_pos (by norm_num) hm) (hd.trans_le (le_max_left d r))).ne')

def schwarzschildProperRadius (m d r : ℝ) := ∫ u in 0..r, (cutoffLapse m d u)⁻¹

private theorem schwarzschildProperRadius_deriv {m d : ℝ} (hm : 0 < m) (hd : 0 < d) (r : ℝ) :
    HasDerivAt (schwarzschildProperRadius m d) (cutoffLapse m d r)⁻¹ r :=
  (((cutoffLapse_cont hm hd).inv₀ (fun u => (cutoffLapse_pos hm hd u).ne')).integral_hasStrictDerivAt 0 r).hasDerivAt

def schwarzschildProperCoordinate {m d : ℝ} (hm : 0 < m) (hd : 0 < d) : ℝ ≃o ℝ := by
  let L := schwarzschildProperRadius m d
  have rate := schwarzschildProperRadius_deriv hm hd
  have mono : StrictMono L := strictMono_of_deriv_pos fun r =>
    (rate r).deriv ▸ inv_pos.mpr (cutoffLapse_pos hm hd r)
  have slope : Monotone (fun r => L r - r) := by
    apply monotone_of_deriv_nonneg fun r => ((rate r).sub (hasDerivAt_id r)).differentiableAt
    intro r
    have diff := ((rate r).sub (hasDerivAt_id r)).deriv
    change deriv (fun r => L r - r) r = _ at diff
    change 0 ≤ deriv (fun r => L r - r) r
    rw [diff, sub_nonneg]
    exact (one_le_inv₀ (cutoffLapse_pos hm hd r)).mpr (cutoffLapse_bounds hm hd r).2
  apply mono.orderIsoOfSurjective _
  apply (show Continuous L from continuous_iff_continuousAt.mpr fun r => (rate r).continuousAt).surjective
  · apply tendsto_atTop_mono' atTop _ (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    simpa [L, schwarzschildProperRadius, sub_nonneg] using slope hr
  · apply tendsto_atBot_mono' atBot _ (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot)
    filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
    simpa [L, schwarzschildProperRadius, sub_nonpos] using slope hr

def schwarzschildRadialExtension {m d : ℝ} (hm : 0 < m) (hd : 0 < d) : CurvedSplitSpacetime ℝ where
  lapse p := cutoffLapse m d ((schwarzschildProperCoordinate hm hd).symm p.2)
  scale _ := 1
  lapseMin := Real.sqrt (d / (2 * m + d))
  lapseMax := 1
  min_pos := Real.sqrt_pos.mpr (div_pos hd (by positivity))
  lower _ := (cutoffLapse_bounds hm hd _).1
  upper _ := (cutoffLapse_bounds hm hd _).2
  scale_pos _ := zero_lt_one
  lapse_cont := (cutoffLapse_cont hm hd).comp ((schwarzschildProperCoordinate hm hd).symm.continuous.comp continuous_snd)
  scale_smooth := contDiff_const

/-- Tortoise radius up to its arbitrary additive constant. -/
def schwarzschildTortoise (m r : ℝ) := r + 2 * m * Real.log r

theorem schwarzschild_tortoise_radial_form {m d r : ℝ} (hm : 0 < m) (hd : 0 < d) (hr : d < r)
    (t dt dr : ℝ) :
    let L := schwarzschildProperCoordinate hm hd
    intervalForm (schwarzschildRadialExtension hm hd) (t, L r) (dt, deriv L r * dr) =
      r / (2 * m + r) * ((deriv (schwarzschildTortoise m) r * dr) ^ 2 - dt ^ 2) := by
  intro L
  let A := Real.sqrt (r / (2 * m + r))
  have pos := hd.trans hr
  have hA : 0 < A := Real.sqrt_pos.mpr (div_pos pos (by positivity))
  have sqA : A ^ 2 = r / (2 * m + r) := Real.sq_sqrt (by positivity)
  have slope : deriv (L : ℝ → ℝ) r = A⁻¹ := by
    change deriv (schwarzschildProperRadius m d) r = _
    simpa [A, cutoffLapse, max_eq_right hr.le] using (schwarzschildProperRadius_deriv hm hd r).deriv
  have lapse : (schwarzschildRadialExtension hm hd).lapse (t, L r) = A := by
    change cutoffLapse m d (L.symm (L r)) = A
    simp [A, cutoffLapse, max_eq_right hr.le]
  have tortoise : HasDerivAt (schwarzschildTortoise m) ((2 * m + r) / r) r := by
    apply ((hasDerivAt_id r).add ((Real.hasDerivAt_log pos.ne').const_mul (2 * m))).congr_deriv
    field_simp
    ring
  have inv : (2 * m + r) / r = (A ^ 2)⁻¹ := by rw [sqA, inv_div]
  change (1 * ‖deriv (L : ℝ → ℝ) r * dr‖) ^ 2 - ((schwarzschildRadialExtension hm hd).lapse (t, L r) * dt) ^ 2 = _
  rw [slope, lapse, tortoise.deriv, inv, ← sqA, one_mul, Real.norm_eq_abs, sq_abs]
  field_simp [hA.ne']

/-! ## Optical time, exact cones, and distinct smooth foliations -/

/-- A primitive of the spatially homogeneous coordinate light speed. Its range
may be a bounded interval or a half-line. -/
structure OpticalTime (G : CurvedSplitSpacetime X) (U : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ U
  rate : ∀ p, HasDerivAt U (lightSpeed G p) p.1

theorem optical_integral {U : ℝ → ℝ} (h : OpticalTime G U) (x : ℝ → X) (a b : ℝ) :
    (∫ z in a..b, lightSpeed G (z, x z)) = U b - U a := by
  have eq : (fun z => lightSpeed G (z, x z)) = deriv U :=
    funext fun z => (h.rate (z, x z)).deriv.symm
  rw [eq]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => (h.smooth.differentiable (by simp) z).hasDerivAt)
    ((h.smooth.continuous_deriv (by simp)).intervalIntegrable _ _)

theorem optical_travel_bound {U : ℝ → ℝ} (h : OpticalTime G U) {k : ℝ} {p q : ℝ × X}
    (edge : Travel G k p q) : dist p.2 q.2 ≤ k * (U q.1 - U p.1) := by
  induction edge with
  | refl => simp
  | @arc s t x arc =>
    simpa only [optical_integral h] using arc.travel s t le_rfl arc.future.le le_rfl
  | @trans p q r _ _ ih jk =>
    exact (dist_triangle p.2 q.2 r.2).trans (by linarith only [ih, jk])

section OpticalCones
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g : CurvedSplitSpacetime E} {U : ℝ → ℝ}

omit [NormedSpace ℝ E] in
theorem optical_strictMono (h : OpticalTime g U) : StrictMono U :=
  strictMono_of_deriv_pos fun t => (h.rate (t, 0)).deriv ▸ lightSpeed_pos g (t, 0)

/-- Linear interpolation in optical time realizes the bound, including null endpoints. -/
theorem optical_travel_iff (h : OpticalTime g U) {k : ℝ} (hk : 0 < k) (p q : ℝ × E) :
    Travel g k p q ↔ dist p.2 q.2 ≤ k * (U q.1 - U p.1) := by
  refine ⟨optical_travel_bound h, fun bound => ?_⟩
  have ht : p.1 ≤ q.1 := (optical_strictMono h).le_iff_le.mp <|
    sub_nonneg.mp <| nonneg_of_mul_nonneg_right ((dist_nonneg.trans bound)) hk
  rcases ht.eq_or_lt with eq | lt
  · have hs : p.2 = q.2 := dist_le_zero.mp (by simpa [eq] using bound)
    exact (Prod.ext eq hs) ▸ Travel.refl _
  have dpos := sub_pos.mpr (optical_strictMono h lt)
  let w := (U q.1 - U p.1)⁻¹ • (q.2 - p.2)
  have hw : ‖w‖ ≤ k := by
    rw [show ‖w‖ = ‖q.2 - p.2‖ / (U q.1 - U p.1) by
      simp [w, norm_smul, abs_of_pos dpos, div_eq_inv_mul], div_le_iff₀ dpos]
    simpa only [dist_comm p.2, dist_eq_norm_sub] using bound
  let x := fun z => p.2 + (U z - U p.1) • w
  have start : x p.1 = p.2 := by simp [x]
  have stop : x q.1 = q.2 := by simp [x, w, smul_smul, dpos.ne']
  have arc : CausalTrack g k x p.1 q.1 := by
    refine ⟨lt, (continuous_const.add ((h.smooth.continuous.sub continuous_const).smul
      continuous_const)).continuousOn, fun a b _ hab _ => ?_⟩
    rw [optical_integral h, dist_comm, dist_eq_norm_sub]
    have delta : x b - x a = (U b - U a) • w := by
      dsimp [x]
      rw [add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right]
    rw [delta, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((optical_strictMono h).monotone hab)), mul_comm]
    exact mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr ((optical_strictMono h).monotone hab))
  simpa only [start, stop] using Travel.arc arc

theorem optical_causal_iff (h : OpticalTime g U) (p q : ℝ × E) :
    CurvedCausalLe g p q ↔ dist p.2 q.2 ≤ U q.1 - U p.1 := by
  simpa using optical_travel_iff h zero_lt_one p q

theorem optical_chronological_iff (h : OpticalTime g U) (p q : ℝ × E) :
    ChronologicalLt g p q ↔ dist p.2 q.2 < U q.1 - U p.1 := by
  constructor
  · rintro ⟨k, _, hk, edge, ne⟩
    have pos := sub_pos.mpr (optical_strictMono h ((travel_time edge).resolve_left ne))
    exact (optical_travel_bound h edge).trans_lt (by simpa using mul_lt_mul_of_pos_right hk pos)
  · intro lt
    have pos := dist_nonneg.trans_lt lt
    obtain ⟨k, low, high⟩ := exists_between ((div_lt_one pos).mpr lt)
    refine ⟨k, (div_nonneg dist_nonneg pos.le).trans_lt low, high,
      (optical_travel_iff h ((div_nonneg dist_nonneg pos.le).trans_lt low) ..).mpr
        ((div_lt_iff₀ pos).mp low).le, ?_⟩
    rintro rfl
    simp at lt

/-- A small positive coordinate-time term makes even a null optical covector
a steep temporal clock with both Cauchy limits. -/
def tiltedClock (U : ℝ → ℝ) (ε : ℝ) (L : E →L[ℝ] ℝ) (p : ℝ × E) :=
  ε * p.1 + U p.1 - L p.2

private theorem linear_le_norm (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (v : E) : L v ≤ ‖v‖ :=
  (le_abs_self _).trans <| (L.le_opNorm v).trans <| by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg v)

theorem tilted_growth (h : OpticalTime g U) (ε : ℝ) {L : E →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1)
    {p q : ℝ × E} (edge : CurvedCausalLe g p q) :
    ε * (q.1 - p.1) ≤ tiltedClock U ε L q - tiltedClock U ε L p := by
  have hl := linear_le_norm L hL (q.2 - p.2)
  rw [map_sub] at hl
  have hd := (optical_causal_iff h p q).mp edge
  rw [dist_comm, dist_eq_norm_sub] at hd
  unfold tiltedClock
  linarith only [hl, hd]

theorem tilted_temporal [CompleteSpace E] (h : OpticalTime g U) {ε : ℝ} (hε : 0 < ε)
    {L : E →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) : IsCauchyTemporal g (tiltedClock U ε L) := by
  have smooth : ContDiff ℝ ∞ (tiltedClock U ε L) :=
    ((contDiff_const.mul contDiff_fst).add (h.smooth.comp contDiff_fst)).sub
      (L.contDiff.comp contDiff_snd)
  refine ⟨⟨smooth.continuous, fun {_ _} edge ne => ?_, fun γ hγ => ?_⟩, smooth, ?_⟩
  · exact sub_pos.mp ((mul_pos hε (sub_pos.mpr ((travel_time edge).resolve_left ne))).trans_le
      (tilted_growth h ε hL edge))
  · obtain ⟨top, bot⟩ := (coordinate_cauchy_time g).ends γ hγ
    let c := tiltedClock U ε L (γ 0) - ε * (γ 0).1
    constructor
    · apply tendsto_atTop_mono' atTop _ (tendsto_atTop_add_const_left atTop c (top.const_mul_atTop hε))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      dsimp [c, Function.comp_def]
      linarith only [tilted_growth h ε hL (hγ.reachable hs)]
    · apply tendsto_atBot_mono' atBot _ (tendsto_atBot_add_const_left atBot c (bot.const_mul_atBot hε))
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
      dsimp [c, Function.comp_def]
      linarith only [tilted_growth h ε hL (hγ.reachable hs)]
  · intro p v hv
    have dt : HasDerivAt (fun r : ℝ => p.1 + r) 1 0 := (hasDerivAt_id 0).const_add _
    have du : HasDerivAt (fun r : ℝ => U (p.1 + r)) (lightSpeed g p) 0 := by
      have outer : HasDerivAt U (lightSpeed g p) (p.1 + 0) := by simpa using h.rate p
      simpa [Function.comp_def] using outer.comp 0 dt
    have dL : HasDerivAt (fun r : ℝ => L (p.2 + r • v)) (L v) 0 := by
      simp only [map_add, map_smul, smul_eq_mul]
      simpa using ((hasDerivAt_id 0).mul_const (L v)).const_add (L p.2)
    have dT := (((dt.const_mul ε).add du).sub dL).deriv
    change 0 < deriv (fun r : ℝ => ε * (p.1 + r) + U (p.1 + r) - L (p.2 + r • v)) 0
    change deriv (fun r : ℝ => ε * (p.1 + r) + U (p.1 + r) - L (p.2 + r • v)) 0 = _ at dT
    rw [dT]
    linarith only [(linear_le_norm L hL v).trans hv, hε]

/-- Separation quantifies over every smooth Cauchy clock. Hahn-Banach supplies
a norming spatial covector for each pair of events outside the cone. -/
theorem causal_iff_every_cauchy_temporal [CompleteSpace E] (h : OpticalTime g U) (p q : ℝ × E) :
    CurvedCausalLe g p q ↔ ∀ T, IsCauchyTemporal g T → T p ≤ T q := by
  constructor
  · intro edge T hT
    by_cases eq : p = q
    · rw [eq]
    exact (hT.strict edge eq).le
  · intro clocks
    have ht : p.1 ≤ q.1 := clocks _ (coordinate_temporal g)
    apply (optical_causal_iff h p q).mpr
    by_contra! outside
    obtain ⟨L, hL, normed⟩ := exists_dual_vector'' ℝ (q.2 - p.2)
    rw [map_sub, ← dist_eq_norm_sub, dist_comm] at normed
    change L q.2 - L p.2 = dist p.2 q.2 at normed
    let gap := dist p.2 q.2 - (U q.1 - U p.1)
    let ε := gap / (q.1 - p.1 + 1)
    have den : 0 < q.1 - p.1 + 1 := by linarith
    have hε : 0 < ε := div_pos (sub_pos.mpr outside) den
    have pays : ε * (q.1 - p.1 + 1) = gap := div_mul_cancel₀ _ den.ne'
    have bad := clocks _ (tilted_temporal h hε hL)
    unfold tiltedClock at bad
    dsimp [gap] at pays
    linarith only [pays, hε, bad, normed]

end OpticalCones

def deSitter (X : Type*) [PseudoMetricSpace X] (H : ℝ) : CurvedSplitSpacetime X where
  lapse := fun _ => 1
  scale := fun t => Real.exp (H * t)
  lapseMin := 1
  lapseMax := 1
  min_pos := zero_lt_one
  lower _ := le_rfl
  upper _ := le_rfl
  scale_pos _ := Real.exp_pos _
  lapse_cont := continuous_const
  scale_smooth := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

def conformalTime (H t : ℝ) := -(Real.exp (-H * t) / H)

theorem deSitter_optical (X : Type*) [PseudoMetricSpace X] {H : ℝ} (hH : 0 < H) :
    OpticalTime (deSitter X H) (conformalTime H) where
  smooth := ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).div_const H).neg
  rate p := by
    have d := (((hasDerivAt_id p.1).const_mul (-H)).exp.div_const H).neg
    apply d.congr_deriv
    simp [lightSpeed, deSitter, Real.exp_neg, neg_mul, field]

theorem deSitter_horizon_integral {H : ℝ} (hH : 0 < H) (t₀ : ℝ) :
    (∫ s in Ioi t₀, 1 / (deSitter X H).scale s) = Real.exp (-H * t₀) / H := by
  simpa [deSitter, neg_mul, Real.exp_neg] using integral_exp_mul_Ioi (neg_lt_zero.mpr hH) t₀

theorem curved_event_horizon_silence {E : Type*} [PseudoMetricSpace E]
    {H t₀ t : ℝ} (hH : 0 < H) (ht : t₀ ≤ t) {x y : E}
    (far : Real.exp (-H * t₀) / H ≤ dist x y) (s : ℝ) :
    ¬ CurvedCausalLe (deSitter E H) (t, x) (s, y) := by
  intro edge
  have travel := optical_travel_bound (deSitter_optical E hH) edge
  rw [one_mul] at travel
  have decay : Real.exp (-H * t) / H ≤ Real.exp (-H * t₀) / H :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith))) hH.le
  change dist x y ≤ -(Real.exp (-H * s) / H) - -(Real.exp (-H * t) / H) at travel
  linarith only [far, decay, travel, div_pos (Real.exp_pos (-H * s)) hH]

/-! ## Curvature and three readings of a spacelike pair -/

def inhomogeneousLapse : CurvedSplitSpacetime ℝ where
  lapse p := 2 + Real.sin p.2
  scale _ := 1
  lapseMin := 1
  lapseMax := 3
  min_pos := zero_lt_one
  lower p := by linarith [Real.neg_one_le_sin p.2]
  upper p := by linarith [Real.sin_le_one p.2]
  scale_pos _ := zero_lt_one
  lapse_cont := continuous_const.add (Real.continuous_sin.comp continuous_snd)
  scale_smooth := contDiff_const

/-- Christoffel coefficients of the diagonal line element in the coordinate
basis. The derivative subscripts refer to the physical time and spatial charts. -/
private def lapseX (g : CurvedSplitSpacetime ℝ) (p : ℝ × ℝ) :=
  deriv (fun x => g.lapse (p.1, x)) p.2
private def lapseT (g : CurvedSplitSpacetime ℝ) (p : ℝ × ℝ) :=
  deriv (fun t => g.lapse (t, p.2)) p.1
private def gammaXtt (g : CurvedSplitSpacetime ℝ) (p : ℝ × ℝ) :=
  g.lapse p * lapseX g p / (g.scale p.1) ^ 2
private def gammaXtx (g : CurvedSplitSpacetime ℝ) (t : ℝ) := deriv g.scale t / g.scale t

/-- The component Rˣₜₓₜ = ∂ₓΓˣₜₜ - ∂ₜΓˣₓₜ + ΓˣₓₘΓᵐₜₜ - ΓˣₜₘΓᵐₓₜ.
Here Γˣₓₓ vanishes, Γᵗₜₜ = ∂ₜα/α and Γᵗₓₜ = ∂ₓα/α. -/
def riemannXtxt (g : CurvedSplitSpacetime ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => gammaXtt g (p.1, x)) p.2 - deriv (gammaXtx g) p.1 +
    gammaXtx g p.1 * (lapseT g p / g.lapse p) -
    gammaXtt g p * (lapseX g p / g.lapse p) - (gammaXtx g p.1) ^ 2

theorem inhomogeneous_lapse_gradient (t : ℝ) :
    deriv (fun x => inhomogeneousLapse.lapse (t, x)) 0 = 1 := by
  simp [inhomogeneousLapse]

theorem inhomogeneous_riemann (t : ℝ) : riemannXtxt inhomogeneousLapse (t, Real.pi / 2) = -3 := by
  have hx (p : ℝ × ℝ) : lapseX inhomogeneousLapse p = Real.cos p.2 :=
    ((Real.hasDerivAt_sin p.2).const_add 2).deriv
  have Γ (p : ℝ × ℝ) : gammaXtt inhomogeneousLapse p = (2 + Real.sin p.2) * Real.cos p.2 := by
    rw [gammaXtt, hx]
    simp [inhomogeneousLapse]
  have zero : gammaXtx inhomogeneousLapse = fun _ => 0 := by
    funext s
    simp [gammaXtx, inhomogeneousLapse]
  have hd := (((Real.hasDerivAt_sin (Real.pi / 2)).const_add 2).mul
    (Real.hasDerivAt_cos (Real.pi / 2))).deriv
  change deriv (fun x => (2 + Real.sin x) * Real.cos x) _ = _ at hd
  norm_num [riemannXtxt, Γ, zero, hx, hd, Real.sin_pi_div_two, Real.cos_pi_div_two]

theorem expanding_riemann (H : ℝ) (p : ℝ × ℝ) : riemannXtxt (deSitter ℝ H) p = -(H ^ 2) := by
  have zero (q : ℝ × ℝ) : gammaXtt (deSitter ℝ H) q = 0 := by simp [gammaXtt, lapseX, deSitter]
  have hubble : gammaXtx (deSitter ℝ H) = fun _ => H := by
    funext t
    have hd := (((hasDerivAt_id t).const_mul H).exp).deriv
    change deriv (fun s : ℝ => Real.exp (H * s)) t = _ at hd
    simp [gammaXtx, deSitter, hd, field]
  simp only [riemannXtxt, zero, hubble]
  simp [lapseT, deSitter]

abbrev expandingPlane := deSitter ℝ 1
abbrev optical := conformalTime 1
def eastClock := tiltedClock optical 1 (ContinuousLinearMap.id ℝ ℝ)
def westClock := tiltedClock optical 1 (-(ContinuousLinearMap.id ℝ ℝ))

theorem east_temporal : IsCauchyTemporal expandingPlane eastClock :=
  tilted_temporal (deSitter_optical ℝ zero_lt_one) zero_lt_one (by simp)
theorem west_temporal : IsCauchyTemporal expandingPlane westClock :=
  tilted_temporal (deSitter_optical ℝ zero_lt_one) zero_lt_one (by simp)

def SpacelikePair (G : CurvedSplitSpacetime X) (p q : ℝ × X) :=
  ¬ CurvedCausalLe G p q ∧ ¬ CurvedCausalLe G q p

theorem curved_andromeda :
    let p : ℝ × ℝ := (0, 0)
    let q : ℝ × ℝ := (0, 1)
    SpacelikePair expandingPlane p q ∧ westClock p < westClock q ∧ eastClock q < eastClock p ∧
      Prod.fst p = Prod.fst q := by
  dsimp only
  have cone := optical_causal_iff (deSitter_optical ℝ zero_lt_one)
  norm_num [SpacelikePair, cone, Real.dist_eq, westClock, eastClock, tiltedClock, conformalTime]

theorem curved_clock_splittings :
    ∀ T ∈ ({westClock, eastClock, Prod.fst} : Set (ℝ × ℝ → ℝ)),
      IsCauchyTemporal expandingPlane T ∧
      ∃ F : (ℝ × ℝ) ≃ₜ ℝ × {p : ℝ × ℝ // T p = 0}, ∀ p, (F p).1 = T p := by
  intro T h
  have valid : IsCauchyTemporal expandingPlane T := by
    rcases h with h | h | h
    · exact h ▸ west_temporal
    · exact h ▸ east_temporal
    · exact (show T = Prod.fst from h) ▸ coordinate_temporal _
  obtain ⟨F, hr, _⟩ := bernal_sanchez_split_cauchy_duality valid.toCauchyTime
  exact ⟨valid, F, hr⟩

/-! ## A punctured expanding plane and its future Cauchy horizon -/

def singularEvent : ℝ × ℝ := (1, 0)
abbrev Punctured := {p : ℝ × ℝ // p ≠ singularEvent}
def initialSlice : Set Punctured := {p | p.val.1 = 0}

/-- A past ray ends at parameter zero. Finite parameter endpoints may be moved
to minus infinity by reparametrization. Absence of a limit is tested in the
punctured topology. -/
structure PastRay (q : Punctured) (γ : ℝ → Punctured) : Prop where
  endsAt : γ 0 = q
  continuous : Continuous γ
  causal : ∀ ⦃s t⦄, s < t → CurvedCausalLe expandingPlane (γ s).val (γ t).val
  pastStrict : StrictMonoOn (fun s => (γ s).val.1) (Iic 0)
  noEndpoint : ¬ ∃ p, Tendsto γ atBot (𝓝 p)

def futureCauchyDev (S : Set Punctured) : Set Punctured :=
  {q | ∀ γ, PastRay q γ → ∃ s ≤ 0, γ s ∈ S}

/-- Timelike arcs in the open subspacetime must miss the deleted event on the
whole closed connecting interval. -/
def puncturedChrono (p q : Punctured) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, γ 0 = p.val ∧ γ 1 = q.val ∧ ContinuousOn γ (Icc 0 1) ∧
    (∀ s ∈ Icc 0 1, γ s ≠ singularEvent) ∧
    ∀ s t, 0 ≤ s → s < t → t ≤ 1 → ChronologicalLt expandingPlane (γ s) (γ t)

def futureCauchyHorizon (S : Set Punctured) : Set Punctured :=
  closure (futureCauchyDev S) \ {p | ∃ q ∈ futureCauchyDev S, puncturedChrono p q}

private theorem optical_plane : OpticalTime expandingPlane optical := deSitter_optical ℝ zero_lt_one

private theorem plane_causal_closed (q : ℝ × ℝ) : IsClosed (causalPast expandingPlane q) := by
  have eq : causalPast expandingPlane q = {p : ℝ × ℝ |
      dist p.2 q.2 ≤ optical q.1 - optical p.1} :=
    Set.ext fun p => optical_causal_iff optical_plane p q
  rw [eq]
  exact isClosed_le (continuous_snd.dist continuous_const)
    (continuous_const.sub (optical_plane.smooth.continuous.comp continuous_fst))

theorem exterior_in_development {q : Punctured} (hq : 0 ≤ q.val.1)
    (exterior : ¬ CurvedCausalLe expandingPlane singularEvent q.val) : q ∈ futureCauchyDev initialSlice := by
  intro γ ray
  let t := fun s => (γ s).val.1
  have ht : Continuous t := continuous_fst.comp (continuous_subtype_val.comp ray.continuous)
  have mono : Monotone t := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | lt
    · rfl
    rcases travel_time (ray.causal lt) with eq | lt
    · exact (congrArg Prod.fst eq).le
    exact lt.le
  have finalTime : 0 ≤ t 0 := by simpa [t, ray.endsAt] using hq
  by_contra missed
  have positive (s : ℝ) (hs : s ≤ 0) : 0 < t s := by
    by_contra! below
    obtain ⟨r, hr, eq⟩ := intermediate_value_Icc hs ht.continuousOn ⟨below, finalTime⟩
    exact missed ⟨r, hr.2, eq⟩
  have bounded : BddBelow (range t) := ⟨0, by
    rintro _ ⟨r, rfl⟩
    rcases le_total r 0 with hr | hr
    · exact (positive r hr).le
    exact finalTime.trans (mono hr)⟩
  obtain ⟨x, hx⟩ := endpoint_of_time_limit ray.causal (tendsto_atBot_ciInf mono bounded)
  let b : ℝ × ℝ := (⨅ r, t r, x)
  have deleted : b = singularEvent := by
    by_contra ne
    exact ray.noEndpoint ⟨⟨b, ne⟩, tendsto_subtype_rng.mpr hx⟩
  apply exterior
  apply Eq.mp (congrArg (fun z => CurvedCausalLe expandingPlane z q.val) deleted)
  apply (plane_causal_closed q.val).mem_of_tendsto hx
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with r hr
  change CurvedCausalLe expandingPlane (γ r).val q.val
  simpa only [ray.endsAt] using ray.causal hr

/-- A ray leaves the missing event at past infinity and reaches q at zero.
The spatial coordinate is linear in conformal time, including on the null boundary. -/
private def fromHoleTime (q : Punctured) (s : ℝ) := 1 + (q.val.1 - 1) * Real.exp s

private def fromHoleSlope (q : Punctured) := q.val.2 / (optical q.val.1 - optical 1)

private def fromHole (q : Punctured) (hq : 1 < q.val.1) (s : ℝ) : Punctured :=
  ⟨(fromHoleTime q s, fromHoleSlope q * (optical (fromHoleTime q s) - optical 1)), by
    intro eq
    have eq' : fromHoleTime q s = 1 := congrArg Prod.fst eq
    have pos := mul_pos (sub_pos.mpr hq) (Real.exp_pos s)
    unfold fromHoleTime at eq'
    linarith⟩

private theorem fromHole_limit (q : Punctured) (hq : 1 < q.val.1) :
    Tendsto (fun s => (fromHole q hq s).val) atBot (𝓝 singularEvent) := by
  have ht : Tendsto (fromHoleTime q) atBot (𝓝 1) := by
    unfold fromHoleTime
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.tendsto_exp_atBot.const_mul (q.val.1 - 1))
  have hx := (((optical_plane.smooth.continuous.continuousAt.tendsto.comp ht).sub_const (optical 1)).const_mul
    (fromHoleSlope q))
  exact ht.prodMk_nhds (by simpa using hx)

private theorem fromHole_mono (q : Punctured) (hq : 1 < q.val.1) : StrictMono (fromHoleTime q) :=
  fun _ _ hab => add_lt_add_right (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hab) (sub_pos.mpr hq)) 1

private theorem fromHole_pastRay {q : Punctured} (edge : CurvedCausalLe expandingPlane singularEvent q.val)
    (hq : 1 < q.val.1) : PastRay q (fromHole q hq) := by
  have pos := sub_pos.mpr (optical_strictMono optical_plane hq)
  have slope : |fromHoleSlope q| ≤ 1 := by
    rw [fromHoleSlope, abs_div, abs_of_pos pos, div_le_one pos]
    simpa [singularEvent, Real.dist_eq] using (optical_causal_iff optical_plane _ _).mp edge
  constructor
  · apply Subtype.ext
    apply Prod.ext
    · simp [fromHole, fromHoleTime]
    · simp [fromHole, fromHoleTime, fromHoleSlope, pos.ne']
  · apply Continuous.subtype_mk
    have ht : Continuous (fromHoleTime q) := continuous_const.add (continuous_const.mul Real.continuous_exp)
    exact ht.prodMk (continuous_const.mul ((optical_plane.smooth.continuous.comp ht).sub continuous_const))
  · intro s t hst
    apply (optical_causal_iff optical_plane _ _).mpr
    have d := sub_pos.mpr (optical_strictMono optical_plane (fromHole_mono q hq hst))
    change dist (fromHoleSlope q * _) (fromHoleSlope q * _) ≤ optical (fromHoleTime q t) - optical (fromHoleTime q s)
    rw [dist_comm, Real.dist_eq, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos d]
    simpa using mul_le_mul_of_nonneg_right slope d.le
  · exact (fromHole_mono q hq).strictMonoOn _
  · rintro ⟨p, hp⟩
    exact p.property (tendsto_nhds_unique (continuous_subtype_val.continuousAt.tendsto.comp hp)
      (fromHole_limit q hq))

theorem deleted_future_outside_development {q : Punctured}
    (edge : CurvedCausalLe expandingPlane singularEvent q.val) : q ∉ futureCauchyDev initialSlice := by
  have hq : 1 < q.val.1 := (travel_time edge).resolve_left (Ne.symm q.property)
  intro dev
  obtain ⟨s, _, hit⟩ := dev _ (fromHole_pastRay edge hq)
  change 1 + (q.val.1 - 1) * Real.exp s = 0 at hit
  linarith only [hit, mul_pos (sub_pos.mpr hq) (Real.exp_pos s)]

private theorem dev_nonnegative {q : Punctured} (hq : q ∈ futureCauchyDev initialSlice) :
    0 ≤ q.val.1 := by
  by_contra! neg
  let t := fun s : ℝ => q.val.1 + 1 - Real.exp (-s)
  have lt (s : ℝ) : t s < 1 := by dsimp [t]; linarith [Real.exp_pos (-s)]
  let γ (s : ℝ) : Punctured := ⟨(t s, q.val.2), fun eq =>
    (lt s).ne (congrArg Prod.fst eq)⟩
  have mono : StrictMono t := fun _ _ h => sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) _
  have ray : PastRay q γ := by
    constructor
    · apply Subtype.ext
      simp [γ, t]
    · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).prodMk
        continuous_const).subtype_mk _
    · intro s u h
      exact vertical_causal _ _ (mono h)
    · exact mono.strictMonoOn _
    · rintro ⟨p, hp⟩
      have bot : Tendsto t atBot atBot := by
        simpa only [t, sub_eq_add_neg, Function.comp_apply] using tendsto_atBot_add_const_left atBot (q.val.1 + 1)
          (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))
      exact not_tendsto_atBot_of_tendsto_nhds
        ((continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hp) bot
  obtain ⟨s, hs, hit⟩ := hq γ ray
  have before := mono.monotone hs
  change t s = 0 at hit
  rw [hit] at before
  simp [t, neg.not_ge] at before

theorem punctured_development_proper : futureCauchyDev initialSlice ⊂ {p : Punctured | 0 ≤ p.val.1} := by
  refine ⟨fun _ h => dev_nonnegative h, fun all => ?_⟩
  let q : Punctured := ⟨(2, 0), by
    intro eq
    have bad : (2 : ℝ) = 1 := congrArg Prod.fst eq
    norm_num at bad⟩
  have e : CurvedCausalLe expandingPlane singularEvent q.val :=
    vertical_causal expandingPlane 0 (by norm_num : (1 : ℝ) < 2)
  exact deleted_future_outside_development e (all (show 0 ≤ q.val.1 by norm_num [q]))

theorem punctured_development_iff (q : Punctured) :
    q ∈ futureCauchyDev initialSlice ↔ 0 ≤ q.val.1 ∧ ¬ CurvedCausalLe expandingPlane singularEvent q.val :=
  ⟨fun h => ⟨dev_nonnegative h, fun edge => deleted_future_outside_development edge h⟩,
    fun h => exterior_in_development h.1 h.2⟩

/-- Right-going null generator of the future Cauchy horizon, parametrized over
the entire real line and asymptotic to the deleted event in the ambient metric. -/
def horizonGenerator (s : ℝ) : Punctured :=
  ⟨(1 + Real.exp s, optical (1 + Real.exp s) - optical 1), fun eq => by
    have h : 1 + Real.exp s = 1 := congrArg Prod.fst eq
    linarith [Real.exp_pos s]⟩

theorem horizonGenerator_limit :
    Tendsto (fun s => (horizonGenerator s).val) atBot (𝓝 singularEvent) := by
  have ht : Tendsto (fun s : ℝ => 1 + Real.exp s) atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.const_add 1)
  exact ht.prodMk_nhds (by simpa using
    ((optical_plane.smooth.continuous.continuousAt.tendsto.comp ht).sub_const (optical 1)))

theorem horizonGenerator_null (s : ℝ) :
    intervalForm expandingPlane (horizonGenerator s).val (deriv (fun u => (horizonGenerator u).val) s) = 0 := by
  let t := 1 + Real.exp s
  have dt := (Real.hasDerivAt_exp s).const_add 1
  have dx := (((optical_plane.rate (t, 0)).comp s dt).sub_const (optical 1))
  have velocity := dt.prodMk dx
  change HasDerivAt (fun u => (horizonGenerator u).val) _ s at velocity
  rw [velocity.deriv]
  change (expandingPlane.scale t * ‖lightSpeed expandingPlane (t, 0) * Real.exp s‖) ^ 2 -
    (1 * Real.exp s) ^ 2 = 0
  have lum : expandingPlane.scale t * lightSpeed expandingPlane (t, 0) = 1 := by simp [lightSpeed, deSitter]
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (lightSpeed_pos _ _) (Real.exp_pos _)), ← mul_assoc, lum, sub_self]

theorem horizonGenerator_causal {s t : ℝ} (hst : s < t) :
    CurvedCausalLe expandingPlane (horizonGenerator s).val (horizonGenerator t).val := by
  apply (optical_causal_iff optical_plane _ _).mpr
  have inc := optical_strictMono optical_plane (add_lt_add_right (Real.exp_lt_exp.mpr hst) 1)
  change dist (optical _ - optical 1) (optical _ - optical 1) ≤ optical (1 + Real.exp t) - optical (1 + Real.exp s)
  rw [dist_comm, Real.dist_eq, sub_sub_sub_cancel_right, abs_of_pos (sub_pos.mpr inc)]

theorem initialSlice_acausal {p q : Punctured} (hp : p ∈ initialSlice) (hq : q ∈ initialSlice)
    (edge : CurvedCausalLe expandingPlane p.val q.val) : p = q := by
  apply Subtype.ext
  exact (travel_time edge).resolve_right (fun h =>
    h.ne ((show p.val.1 = 0 from hp).trans (show q.val.1 = 0 from hq).symm))

theorem slice_disjoint_horizon : Disjoint initialSlice (futureCauchyHorizon initialSlice) := by
  apply Set.disjoint_left.mpr
  intro p hp hh
  have t0 : p.val.1 = 0 := hp
  let q : Punctured := ⟨(1 / 2, p.val.2), by
    intro eq
    have bad : (1 / 2 : ℝ) = 1 := congrArg Prod.fst eq
    norm_num at bad⟩
  apply hh.2
  refine ⟨q, exterior_in_development (by norm_num [q]) ?_, ?_⟩
  · intro edge
    rcases travel_time edge with eq | lt
    · have := congrArg Prod.fst eq
      norm_num [q, singularEvent] at this
    · norm_num [q, singularEvent] at lt
  · refine ⟨fun s => (s / 2, p.val.2), Prod.ext (by simpa using t0.symm) rfl,
      by simp [q], (continuous_id.div_const _ |>.prodMk continuous_const).continuousOn, ?_, ?_⟩
    · intro s hs eq
      have z : s / 2 = 1 := congrArg Prod.fst eq
      linarith only [z, hs.2]
    · intro s t _ hst _
      apply (optical_chronological_iff optical_plane _ _).mpr
      simpa using sub_pos.mpr (optical_strictMono optical_plane (show s / 2 < t / 2 by linarith))

theorem generator_on_future_horizon (s : ℝ) :
    horizonGenerator s ∈ futureCauchyHorizon initialSlice := by
  let t := 1 + Real.exp s
  let d := optical t - optical 1
  have ht : 1 < t := by dsimp [t]; linarith [Real.exp_pos s]
  have hd : 0 < d := sub_pos.mpr (optical_strictMono optical_plane ht)
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    let q : Punctured := ⟨(t, d + ε / 2), fun eq => ht.ne' (congrArg Prod.fst eq)⟩
    refine ⟨q, exterior_in_development (by change 0 ≤ t; linarith) ?_, ?_⟩
    · rw [optical_causal_iff optical_plane]
      change ¬ dist (0 : ℝ) (d + ε / 2) ≤ d
      rw [dist_zero_left, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · change max (dist t t) (dist d (d + ε / 2)) < ε
      simp [abs_of_pos hε, hε]
  · rintro ⟨q, dev, γ, hs, he, _, _, timelike⟩
    have future := timelike 0 1 le_rfl zero_lt_one le_rfl
    rw [hs, he, optical_chronological_iff optical_plane] at future
    apply deleted_future_outside_development _ dev
    apply (optical_causal_iff optical_plane _ _).mpr
    have tri := dist_triangle (0 : ℝ) d q.val.2
    have normd : dist (0 : ℝ) d = d := by simp [Real.norm_eq_abs, abs_of_pos hd]
    rw [normd] at tri
    change dist d q.val.2 < optical q.val.1 - optical t at future
    change dist (0 : ℝ) q.val.2 ≤ optical q.val.1 - optical 1
    dsimp [d] at tri
    linarith only [tri, future]

theorem past_inextendible_horizon_generator :
    PastRay (horizonGenerator 0) horizonGenerator ∧
      range horizonGenerator ⊆ futureCauchyHorizon initialSlice ∧
      Tendsto (fun s => (horizonGenerator s).val) atBot (𝓝 singularEvent) := by
  refine ⟨⟨rfl, ?_, fun {_ _} h => horizonGenerator_causal h, ?_, ?_⟩,
    Set.range_subset_iff.mpr generator_on_future_horizon, horizonGenerator_limit⟩
  · have ht : Continuous (fun s : ℝ => 1 + Real.exp s) := continuous_const.add Real.continuous_exp
    exact (ht.prodMk ((optical_plane.smooth.continuous.comp ht).sub continuous_const)).subtype_mk _
  · intro a _ b _ h
    exact add_lt_add_right (Real.exp_lt_exp.mpr h) 1
  · rintro ⟨p, hp⟩
    exact p.property (tendsto_nhds_unique (continuous_subtype_val.continuousAt.tendsto.comp hp)
      horizonGenerator_limit)

/-! ## Global hyperbolicity, proper time, and dependence on petition histories -/

structure GloballyHyperbolic (G : CurvedSplitSpacetime X) : Prop where
  causal : ∀ p q, CurvedCausalLe G p q → CurvedCausalLe G q p → p = q
  compactDiamonds : ∀ p q, IsCompact (causalFuture G p ∩ causalPast G q)

/-- In a proper spatial metric, the uniform optical budget bounds every causal
diamond. Closed past and future cones then give compactness. -/
theorem globally_hyperbolic_of_closed_cones [ProperSpace X]
    (past : ∀ p, IsClosed (causalPast G p)) (future : ∀ p, IsClosed (causalFuture G p)) :
    GloballyHyperbolic G := by
  refine ⟨fun _ _ => curvedCausalLe_antisymm, fun p q => ?_⟩
  let R := speedBudget G q.1 - speedBudget G p.1
  apply (isCompact_Icc.prod (isCompact_closedBall p.2 R)).of_isClosed_subset ((future p).inter (past q))
  rintro z ⟨left, right⟩
  have ordered {a b : ℝ × X} (edge : CurvedCausalLe G a b) : a.1 ≤ b.1 :=
    (travel_time edge).elim (fun eq => (congrArg Prod.fst eq).le) LT.lt.le
  refine ⟨⟨ordered left, ordered right⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_comm]
  dsimp [R]
  linarith only [causal_distance_budget left, causal_distance_budget right, dist_nonneg (x := z.2) (y := q.2)]

theorem globally_hyperbolic_of_distance_cones [ProperSpace X] {U : ℝ → ℝ} (smooth : Continuous U)
    (cone : ∀ p q, CurvedCausalLe G p q ↔ dist p.2 q.2 ≤ U q.1 - U p.1) : GloballyHyperbolic G := by
  apply globally_hyperbolic_of_closed_cones
  · intro a
    rw [show causalPast G a = {z : ℝ × X | dist z.2 a.2 ≤ U a.1 - U z.1} from
      Set.ext fun _ => cone _ _]
    exact isClosed_le (continuous_snd.dist continuous_const)
      (continuous_const.sub (smooth.comp continuous_fst))
  · intro a
    rw [show causalFuture G a = {z : ℝ × X | dist a.2 z.2 ≤ U z.1 - U a.1} from
      Set.ext fun _ => cone _ _]
    exact isClosed_le (continuous_const.dist continuous_snd)
      ((smooth.comp continuous_fst).sub continuous_const)

theorem optical_globally_hyperbolic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {g : CurvedSplitSpacetime E} {U : ℝ → ℝ} (h : OpticalTime g U) :
    GloballyHyperbolic g :=
  globally_hyperbolic_of_distance_cones h.smooth.continuous (optical_causal_iff h)

abbrev ResponsePlan (M : Type*) := Set M → M → Prop

def DependsOn {M : Type*} (rel : M → M → Prop) (P : ResponsePlan M) : Prop :=
  ∀ H K e, (∀ p, rel p e → (p ∈ H ↔ p ∈ K)) → (P H e ↔ P K e)

def StrictEdge (G : CurvedSplitSpacetime X) (p q : ℝ × X) := CurvedCausalLe G p q ∧ p ≠ q

/-- Complete-course covariance under physical relabelings preserving the curved order. -/
def CompletePlan (G : CurvedSplitSpacetime X) (P : ResponsePlan (ℝ × X)) : Prop :=
  ∀ f : (ℝ × X) ≃ₜ (ℝ × X), (∀ p q, CurvedCausalLe G (f p) (f q) ↔ CurvedCausalLe G p q) →
    ∀ H e, P (f '' H) (f e) ↔ P H e

def CausalOpenPlan (G : CurvedSplitSpacetime X) := DependsOn (StrictEdge G)
def FoliatedPlan {M : Type*} (T : M → ℝ) := DependsOn (fun p q => T p < T q)

def Influences {M : Type*} (P : ResponsePlan M) (p e : M) :=
  ∃ H K, (∀ z, z ≠ p → (z ∈ H ↔ z ∈ K)) ∧ P H e ∧ ¬ P K e

theorem individual_response_requires_edge {M : Type*} {rel : M → M → Prop} {P : ResponsePlan M}
    (localRule : DependsOn rel P) {p e : M} (hit : Influences P p e) : rel p e := by
  obtain ⟨H, K, agree, yes, no⟩ := hit
  by_contra absent
  exact no ((localRule H K e fun z hz => agree z (fun eq => absent (eq ▸ hz))).mp yes)

/-- Express both the petition set and the response event in the new coordinates. -/
def transportPlan {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (F : M ≃ₜ N) (P : ResponsePlan M) : ResponsePlan N :=
  fun H e => P (F ⁻¹' H) (F.symm e)

private theorem dependsOn_transport_iff {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (F : M ≃ₜ N) (R : N → N → Prop) (P : ResponsePlan M) :
    DependsOn (fun p q => R (F p) (F q)) P ↔ DependsOn R (transportPlan F P) := by
  constructor
  · intro localRule H K e agree
    apply localRule
    intro p edge
    exact agree (F p) (by simpa only [F.apply_symm_apply] using edge)
  · intro localRule H K e agree
    have h := localRule (F.symm ⁻¹' H) (F.symm ⁻¹' K) (F e) (fun p edge =>
      agree (F.symm p) (by simpa only [F.apply_symm_apply] using edge))
    simpa [transportPlan, Set.preimage_preimage, Function.comp_def] using h

/-- A Cauchy crossing supplies a unique slice observation on each history.
Within that slice neither causal nor clock-local decisions can read an
individual petition. In splitting coordinates clock locality is exactly
dependence on petitions with smaller first coordinate. -/
theorem cauchy_splitting_shapes_causal_and_foliated_plans {T : ℝ × X → ℝ} (h : CauchyTime G T) :
    (∀ c : ℝ, Acausal G (T ⁻¹' {c}) ∧
      (∀ P, CausalOpenPlan G P ∨ FoliatedPlan T P → ∀ p ∈ T ⁻¹' {c}, ∀ q ∈ T ⁻¹' {c},
        ¬ Influences P p q) ∧
      ∀ γ, Inextendible G γ → ∃! r, γ r ∈ T ⁻¹' {c}) ∧
    ∀ P, FoliatedPlan T P ↔ DependsOn (fun a b => a.1 < b.1) (transportPlan (cauchySplitting h) P) := by
  refine ⟨fun c => ?_, fun P => dependsOn_transport_iff (cauchySplitting h) (fun a b => a.1 < b.1) P⟩
  have level := cauchy_level h c
  refine ⟨level.acausal, ?_, level.intersects⟩
  intro P rule p hp q hq hit
  rcases rule with causal | foliated
  · have edge := individual_response_requires_edge causal hit
    exact edge.2 (level.acausal hp hq edge.1)
  · exact (individual_response_requires_edge foliated hit).ne
      ((show T p = c from hp).trans (show T q = c from hq).symm)

def petitionRule {M : Type*} (rel : M → M → Prop) : ResponsePlan M :=
  fun H e => ∃ z ∈ H, rel z e

theorem petitionRule_local {M : Type*} (rel : M → M → Prop) : DependsOn rel (petitionRule rel) := by
  intro H K e agree
  constructor <;> rintro ⟨p, hp, edge⟩
  · exact ⟨p, (agree p edge).mp hp, edge⟩
  · exact ⟨p, (agree p edge).mpr hp, edge⟩

theorem petitionRule_reads {M : Type*} {rel : M → M → Prop} {p q : M} (edge : rel p q) :
    Influences (petitionRule rel) p q :=
  ⟨{p}, ∅, fun z hz => by simp [hz], ⟨p, rfl, edge⟩, fun ⟨_, impossible, _⟩ => impossible⟩

private theorem petitionRule_covariant {M : Type*} [TopologicalSpace M] (f : M ≃ₜ M)
    {R : M → M → Prop} (invariant : ∀ p e, R (f p) (f e) ↔ R p e) (H : Set M) (e : M) :
    petitionRule R (f '' H) (f e) ↔ petitionRule R H e := by
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, edge⟩
    exact ⟨p, hp, (invariant p e).mp edge⟩
  · rintro ⟨p, hp, edge⟩
    exact ⟨f p, ⟨p, hp, rfl⟩, (invariant p e).mpr edge⟩

theorem causal_and_spacelike_rules_complete (G : CurvedSplitSpacetime X) :
    CompletePlan G (petitionRule (StrictEdge G)) ∧ CompletePlan G (petitionRule (SpacelikePair G)) := by
  constructor <;> intro f iso
  · exact petitionRule_covariant f fun p q => and_congr (iso p q) f.injective.ne_iff
  · exact petitionRule_covariant f fun p q => and_congr (not_congr (iso p q)) (not_congr (iso q p))

/-- Spatial reflection preserves the expanding cones and reverses the west
clock's ordering of two simultaneous sites. -/
theorem west_foliated_plan_not_complete :
    ¬ CompletePlan expandingPlane (petitionRule fun u v => westClock u < westClock v) := by
  intro covariant
  let f := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
  have iso (p q : ℝ × ℝ) : CurvedCausalLe expandingPlane (f p) (f q) ↔ CurvedCausalLe expandingPlane p q := by
    rw [optical_causal_iff optical_plane, optical_causal_iff optical_plane]
    change dist (-p.2) (-q.2) ≤ optical q.1 - optical p.1 ↔ _
    rw [dist_neg_neg]
  have grant : petitionRule (fun u v => westClock u < westClock v) {(0, 0)} (0, 1) :=
    ⟨(0, 0), rfl, curved_andromeda.2.1⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, reversed⟩ := (covariant f iso _ _).mpr grant
  obtain rfl : z = (0, 0) := hz
  change westClock (0, -(0 : ℝ)) < westClock (0, -(1 : ℝ)) at reversed
  norm_num [westClock, tiltedClock] at reversed
  linarith only [reversed]

def anywhere {M : Type*} : ResponsePlan M := fun H _ => H.Nonempty

/-- A strict predecessor witnessed by a causal ray inside the punctured spacetime. -/
def puncturedRayPast (p q : Punctured) : Prop :=
  ∃ γ, PastRay q γ ∧ ∃ s < 0, γ s = p

theorem puncturedRayPast_strict {p q : Punctured} (past : puncturedRayPast p q) :
    StrictEdge expandingPlane p.val q.val := by
  obtain ⟨γ, ray, s, hs, rfl⟩ := past
  have lt : (γ s).val.1 < (γ 0).val.1 := ray.pastStrict (mem_Iic.mpr hs.le) self_mem_Iic hs
  rw [ray.endsAt] at lt
  exact ⟨by simpa only [ray.endsAt] using ray.causal hs, fun eq => lt.ne (congrArg Prod.fst eq)⟩

private theorem punctured_vertical_chrono (q : Punctured) {t : ℝ} (ht : q.val.1 < t)
    (avoids : ∀ u ≤ t, (u, q.val.2) ≠ singularEvent) :
    puncturedChrono q ⟨(t, q.val.2), avoids t le_rfl⟩ := by
  let time := fun s : ℝ => q.val.1 + s * (t - q.val.1)
  have mono : StrictMono time := fun _ _ lt => add_lt_add_right (mul_lt_mul_of_pos_right lt (sub_pos.mpr ht)) _
  have start : time 0 = q.val.1 := by simp [time]
  have stop : time 1 = t := by simp [time]
  have cont : Continuous time := continuous_const.add (continuous_id.mul continuous_const)
  refine ⟨fun s => (time s, q.val.2), Prod.ext start rfl, Prod.ext stop rfl,
    (cont.prodMk continuous_const).continuousOn, fun s hs => avoids _ ((mono.monotone hs.2).trans_eq stop), ?_⟩
  intro s u _ hsu _
  apply (optical_chronological_iff optical_plane _ _).mpr
  simpa using sub_pos.mpr (optical_strictMono optical_plane (mono hsu))

private theorem horizon_in_deleted_future {q : Punctured} (h : q ∈ futureCauchyHorizon initialSlice) :
    CurvedCausalLe expandingPlane singularEvent q.val := by
  by_contra outside
  have nonneg : 0 ≤ q.val.1 :=
    closure_minimal (t := {z : Punctured | 0 ≤ z.val.1}) (fun _ => dev_nonnegative)
      (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)) h.1
  have gap : optical q.val.1 - optical 1 < dist 0 q.val.2 :=
    lt_of_not_ge (fun bound => outside ((optical_causal_iff optical_plane _ _).mpr bound))
  have near : ∀ᶠ t in 𝓝[>] q.val.1, optical t - optical 1 < dist 0 q.val.2 :=
    ((optical_plane.smooth.continuous.continuousAt.tendsto.sub_const _).eventually
      (gt_mem_nhds gap)).filter_mono nhdsWithin_le_nhds
  have after : ∀ᶠ t in 𝓝[>] q.val.1, q.val.1 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htGap⟩ := (after.and near).exists
  have avoids (u : ℝ) (hu : u ≤ t) : (u, q.val.2) ≠ singularEvent := by
    intro eq
    have time : u = 1 := congrArg Prod.fst eq
    have space : q.val.2 = 0 := congrArg Prod.snd eq
    rw [space, dist_self] at htGap
    exact (sub_neg.mp htGap).not_ge ((optical_strictMono optical_plane).monotone (time.symm.trans_le hu))
  let z : Punctured := ⟨(t, q.val.2), avoids t le_rfl⟩
  have exterior : ¬ CurvedCausalLe expandingPlane singularEvent z.val :=
    fun edge => htGap.not_ge ((optical_causal_iff optical_plane singularEvent z.val).mp edge)
  have dev := exterior_in_development (q := z) (nonneg.trans ht.le) exterior
  exact h.2 ⟨z, dev, punctured_vertical_chrono q ht avoids⟩

/-- Two fixed histories of the same strict-past petition rule. The nonempty
history propagates along rays emerging from the hole. Initial data and the
whole development agree, yet every event in the deleted future, including
the future horizon and its null generator, distinguishes the two histories. -/
theorem punctured_horizon_breaks_slice_determination :
    ∃ (P : ResponsePlan Punctured) (H K : Set Punctured), DependsOn puncturedRayPast P ∧
      DependsOn (fun u v : Punctured => StrictEdge expandingPlane u.val v.val) P ∧ H ≠ K ∧
      (∀ q, (q ∈ H ↔ P H q) ∧ (q ∈ K ↔ P K q)) ∧
      (∀ q ∈ initialSlice ∪ futureCauchyDev initialSlice, q ∈ H ↔ q ∈ K) ∧
      (∀ q : Punctured, CurvedCausalLe expandingPlane singularEvent q.val → P K q ∧ ¬ P H q) ∧
      (∀ q ∈ futureCauchyHorizon initialSlice, P K q ∧ ¬ P H q) ∧
      (∀ s, horizonGenerator s ∈ futureCauchyHorizon initialSlice ∧
        P K (horizonGenerator s) ∧ ¬ P H (horizonGenerator s)) := by
  let K := {q : Punctured | CurvedCausalLe expandingPlane singularEvent q.val}
  let P := petitionRule puncturedRayPast
  have localRule : DependsOn puncturedRayPast P := petitionRule_local _
  have causal : DependsOn (fun u v : Punctured => StrictEdge expandingPlane u.val v.val) P :=
    fun H J e agree => localRule H J e fun z past => agree z (puncturedRayPast_strict past)
  have empty (q : Punctured) : ¬ P ∅ q := fun ⟨_, impossible, _⟩ => impossible
  have fixed (q : Punctured) : q ∈ K ↔ P K q := by
    constructor
    · intro edge
      have hq : 1 < q.val.1 := (travel_time edge).resolve_left (Ne.symm q.property)
      have ray := fromHole_pastRay edge hq
      let p := fromHole q hq (-1)
      refine ⟨p, ?_, fromHole q hq, ray, -1, by norm_num, rfl⟩
      apply (plane_causal_closed p.val).mem_of_tendsto (fromHole_limit q hq)
      filter_upwards [eventually_lt_atBot (-1 : ℝ)] with s hs
      exact ray.causal hs
    · rintro ⟨_, edge, γ, ray, s, hs, rfl⟩
      exact edge.trans (by simpa only [ray.endsAt] using ray.causal hs)
  have signal (q : Punctured) (edge : q ∈ K) := And.intro ((fixed q).mp edge) (empty q)
  have horizon (q : Punctured) (hq : q ∈ futureCauchyHorizon initialSlice) := signal q (horizon_in_deleted_future hq)
  refine ⟨P, ∅, K, localRule, causal, ?_, fun q => ⟨iff_of_false (fun h => h) (empty q), fixed q⟩,
    ?_, signal, horizon, fun s => ⟨generator_on_future_horizon s, horizon _ (generator_on_future_horizon s)⟩⟩
  · intro eq
    have hk : horizonGenerator 0 ∈ K := horizon_in_deleted_future (generator_on_future_horizon 0)
    exact (Set.notMem_empty _) (eq ▸ hk)
  · intro q hq
    apply iff_of_false (fun h => h)
    intro edge
    apply deleted_future_outside_development edge
    rcases hq with slice | dev
    · exact fun γ ray => ⟨0, le_rfl, ray.endsAt ▸ slice⟩
    · exact dev

theorem anywhere_complete (G : CurvedSplitSpacetime X) : CompletePlan G anywhere :=
  fun _ _ _ _ => Set.image_nonempty

theorem anywhere_reads {M : Type*} (p e : M) : Influences anywhere p e :=
  ⟨{p}, ∅, fun z hz => by simp [hz], ⟨p, rfl⟩, Set.not_nonempty_empty⟩

structure ProperTimeWorldline {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : CurvedSplitSpacetime E) (γ : ℝ → ℝ × E) : Prop extends IsFutureCausalCurve g γ where
  regular : ContDiff ℝ 1 γ
  unitTimelike : ∀ s, intervalForm g (γ s) (deriv γ s) = -1

section ProperTime
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g : CurvedSplitSpacetime E} {γ : ℝ → ℝ × E}

private theorem worldline_time_derivative (h : ProperTimeWorldline g γ) (s : ℝ) :
    HasDerivAt (fun t => (γ t).1) (deriv γ s).1 s :=
  (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s
    ((h.regular.differentiable (by simp) s).hasDerivAt)

theorem properTime_lapse_rate (h : ProperTimeWorldline g γ) (s : ℝ) :
    1 / g.lapse (γ s) ≤ (deriv γ s).1 := by
  have lapse := g.min_pos.trans_le (g.lower (γ s))
  have dt := h.time_strict.monotone.deriv_nonneg (x := s)
  rw [(worldline_time_derivative h s).deriv] at dt
  have unit := h.unitTimelike s
  unfold intervalForm at unit
  apply (div_le_iff₀ lapse).mpr
  rw [mul_comm]
  apply (sq_le_sq₀ zero_le_one (mul_nonneg lapse.le dt)).mp
  nlinarith only [unit, sq_nonneg (g.scale (γ s).1 * ‖(deriv γ s).2‖)]

theorem properTime_dilation (h : ProperTimeWorldline g γ) {s t : ℝ} (hst : s ≤ t) :
    t - s ≤ g.lapseMax * ((γ t).1 - (γ s).1) := by
  have maxPos := (g.min_pos.trans_le (g.lower (γ s))).trans_le (g.upper _)
  have rate (u : ℝ) : 1 / g.lapseMax ≤ deriv (fun v => (γ v).1) u := by
    rw [(worldline_time_derivative h u).deriv]
    exact (one_div_le_one_div_of_le (g.min_pos.trans_le (g.lower _)) (g.upper _)).trans
      (properTime_lapse_rate h u)
  have bound := mul_sub_le_image_sub_of_le_deriv
    (fun u => (worldline_time_derivative h u).differentiableAt) rate hst
  rw [one_div, inv_mul_le_iff₀ maxPos] at bound
  exact bound

theorem expanding_properTime_dilation {γ : ℝ → ℝ × ℝ} (h : ProperTimeWorldline expandingPlane γ)
    {s t : ℝ} (hst : s ≤ t) : t - s ≤ (γ t).1 - (γ s).1 := by
  simpa [deSitter] using properTime_dilation h hst

end ProperTime

open DDF.DeepReality.BGVGeodesicIncompleteness in
/-- Pointwise normalization of the BGV radial tangent in the split tensor.
The lapse converts the time component at this event. Integrating these vectors
to a proper-time worldline would require a separate existence proof. -/
theorem bgv_radial_unit_tangent (g : CurvedSplitSpacetime ℝ) (p : ℝ × ℝ) (m : ℝ) :
    intervalForm g p (lorentz g.scale m p.1 / g.lapse p, radialVelocity g.scale m p.1) = -1 := by
  have α := (g.min_pos.trans_le (g.lower p)).ne'
  have a := (g.scale_pos p.1).ne'
  have radial : (g.scale p.1 * ‖radialVelocity g.scale m p.1‖) ^ 2 = (m / g.scale p.1) ^ 2 := by
    rw [mul_pow, Real.norm_eq_abs, sq_abs, radialVelocity]
    field_simp [a]
  have time : g.lapse p * (lorentz g.scale m p.1 / g.lapse p) = lorentz g.scale m p.1 := by field_simp
  change (g.scale p.1 * ‖radialVelocity g.scale m p.1‖) ^ 2 -
    (g.lapse p * (lorentz g.scale m p.1 / g.lapse p)) ^ 2 = -1
  rw [radial, time]
  linarith only [unit_timelike g.scale m p.1]

theorem worldline_order {γ : ℝ → ℝ × X} (h : IsFutureCausalCurve G γ) (s t : ℝ) :
    StrictEdge G (γ s) (γ t) ↔ s < t :=
  ⟨fun edge => h.time_strict.lt_iff_lt.mp ((travel_time edge.1).resolve_left edge.2),
    fun lt => ⟨h.reachable lt, fun eq => (h.time_strict lt).ne (congrArg Prod.fst eq)⟩⟩

/-- An actual individual influence under any causal rule requires a positive
proper-time lag, bounded by the lapse times elapsed coordinate time. -/
theorem properTime_influence_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : CurvedSplitSpacetime E} {γ : ℝ → ℝ × E} (h : ProperTimeWorldline g γ)
    {P : ResponsePlan (ℝ × E)} (rule : CausalOpenPlan g P) {s t : ℝ} (hit : Influences P (γ s) (γ t)) :
    s < t ∧ t - s ≤ g.lapseMax * ((γ t).1 - (γ s).1) := by
  have past := (worldline_order h.toIsFutureCausalCurve s t).mp (individual_response_requires_edge rule hit)
  exact ⟨past, properTime_dilation h past.le⟩

theorem worldline_sequential_iff {γ : ℝ → ℝ × X} (h : IsFutureCausalCurve G γ) (P : ResponsePlan ℝ) :
    DependsOn (fun s t => StrictEdge G (γ s) (γ t)) P ↔ DependsOn (· < ·) P := by
  have eq : (fun s t => StrictEdge G (γ s) (γ t)) = (· < ·) :=
    funext fun s => funext fun t => propext (worldline_order h s t)
  rw [eq]

/-- The events at which the sampled course supplies a free petition. -/
def worldlinePetitions {M : Type*} (γ : ℝ → M) (τ : ℕ → ℝ) (c : Course) : Set M :=
  {e | ∃ n, c n = .free ∧ e = γ (τ n)}

/-- Even simultaneous changes to all current and later petitions preserve the reply. -/
theorem worldline_nonanticipation {γ : ℝ → ℝ × X} (h : IsFutureCausalCurve G γ)
    {τ : ℕ → ℝ} (later : StrictMono τ) {P} (rule : CausalOpenPlan G P)
    (c d : Course) (n : ℕ) (agree : ∀ m < n, c m = .free ↔ d m = .free) :
    P (worldlinePetitions γ τ c) (γ (τ n)) ↔ P (worldlinePetitions γ τ d) (γ (τ n)) := by
  apply rule
  intro e edge
  have before (m : ℕ) (eq : e = γ (τ m)) : m < n :=
    later.lt_iff_lt.mp ((worldline_order h _ _).mp (eq ▸ edge))
  constructor <;> rintro ⟨m, free, eq⟩
  · exact ⟨m, (agree m (before m eq)).mp free, eq⟩
  · exact ⟨m, (agree m (before m eq)).mpr free, eq⟩

/-- Read the last scheduled observation in the strict causal past of the reply.
If that past has no last observation, this rule withholds. -/
def latestWorldlineReply (G : CurvedSplitSpacetime X) (γ : ℝ → ℝ × X) (τ : ℕ → ℝ) :
    ResponsePlan (ℝ × X) := fun H e =>
  ∃ n, γ (τ n) ∈ H ∧ StrictEdge G (γ (τ n)) e ∧ ∀ m, StrictEdge G (γ (τ m)) e → m ≤ n

theorem latestWorldlineReply_causal (G : CurvedSplitSpacetime X) (γ : ℝ → ℝ × X) (τ : ℕ → ℝ) :
    CausalOpenPlan G (latestWorldlineReply G γ τ) := by
  intro H K e agree
  constructor <;> rintro ⟨n, free, edge, last⟩
  · exact ⟨n, (agree _ edge).mp free, edge, last⟩
  · exact ⟨n, (agree _ edge).mpr free, edge, last⟩

theorem worldline_next_reply_iff_free {γ : ℝ → ℝ × X} (h : IsFutureCausalCurve G γ)
    {τ : ℕ → ℝ} (later : StrictMono τ) (c : Course) (n : ℕ) :
    latestWorldlineReply G γ τ (worldlinePetitions γ τ c) (γ (τ (n + 1))) ↔ c n = .free := by
  have past (m : ℕ) : StrictEdge G (γ (τ m)) (γ (τ (n + 1))) ↔ m ≤ n :=
    (worldline_order h _ _).trans (later.lt_iff_lt.trans Nat.lt_succ_iff)
  constructor
  · rintro ⟨k, ⟨m, free, eq⟩, edge, last⟩
    have kn : k = n := le_antisymm ((past k).mp edge) (last n ((past n).mpr le_rfl))
    have km : k = m := later.injective (h.time_strict.injective (congrArg Prod.fst eq))
    exact (km.symm.trans kn) ▸ free
  · intro free
    exact ⟨n, ⟨n, free, rfl⟩, (past n).mpr le_rfl, fun m => (past m).mp⟩

private theorem latestWorldlineReply_reads {γ : ℝ → ℝ × X} (h : IsFutureCausalCurve G γ)
    {τ : ℕ → ℝ} (later : StrictMono τ) (n : ℕ) :
    Influences (latestWorldlineReply G γ τ) (γ (τ n)) (γ (τ (n + 1))) := by
  refine ⟨{γ (τ n)}, ∅, fun z hz => by simp [hz],
    ⟨n, rfl, (worldline_order h _ _).mpr (later (Nat.lt_succ_self n)), ?_⟩,
    fun ⟨_, impossible, _⟩ => impossible⟩
  exact fun m edge => Nat.le_of_lt_succ (later.lt_iff_lt.mp ((worldline_order h _ _).mp edge))

/-- Petition n is made at reading n. Its reply is observed at the next reading,
so the deciding event has strictly past access to the petition. -/
def WorldlineRealizes {M : Type*} (P : ResponsePlan M) (γ : ℝ → M) (τ : ℕ → ℝ)
    (c : Course) (r : ℕ → Reply) : Prop :=
  ∀ n, r n = .grant ↔ P (worldlinePetitions γ τ c) (γ (τ (n + 1)))

/-- Every causal plan restricts to a non-anticipating rule. One such plan,
uniform over all courses, realizes exactly the optimal replies and exactly
the open paths. Each petition-to-reply interval obeys the lapse bound. -/
theorem proper_time_course_iff_open_path {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : CurvedSplitSpacetime E} {γ : ℝ → ℝ × E} (h : ProperTimeWorldline g γ)
    {a : Agent W} (good : a.Good) (rangeOK : a.character.InRange) {τ : ℕ → ℝ} (later : StrictMono τ) :
    (∀ P, CausalOpenPlan g P → ∀ c d n, (∀ m < n, c m = .free ↔ d m = .free) →
      (P (worldlinePetitions γ τ c) (γ (τ n)) ↔ P (worldlinePetitions γ τ d) (γ (τ n)))) ∧
    ∃ P, CausalOpenPlan g P ∧
      (∀ n, Influences P (γ (τ n)) (γ (τ (n + 1))) ∧
        τ (n + 1) - τ n ≤ g.lapseMax * ((γ (τ (n + 1))).1 - (γ (τ n)).1)) ∧
      ∀ c r, (WorldlineRealizes P γ τ c r ↔ IsPlan a.character c r) ∧
      (WorldlineRealizes P γ τ c r ↔ ∀ n, (responseFrame a.respond).access
        (prefixHistory c r n) (prefixHistory c r (n + 1))) := by
  have causal := latestWorldlineReply_causal g γ τ
  have hit := latestWorldlineReply_reads h.toIsFutureCausalCurve later
  refine ⟨fun _ => worldline_nonanticipation h.toIsFutureCausalCurve later, latestWorldlineReply g γ τ, causal,
    fun n => ⟨hit n, (properTime_influence_bound h causal (hit n)).2⟩, fun c r => ?_⟩
  have step (n : ℕ) : (r n = .grant ↔ latestWorldlineReply g γ τ
      (worldlinePetitions γ τ c) (γ (τ (n + 1)))) ↔ a.character.Optimal (c n) (r n) := by
    rw [worldline_next_reply_iff_free h.toIsFutureCausalCurve later, optimal_iff_responsive rangeOK]
    cases c n <;> cases r n <;> simp [responsive]
  have realizes : WorldlineRealizes (latestWorldlineReply g γ τ) γ τ c r ↔ IsPlan a.character c r :=
    forall_congr' step
  exact ⟨realizes, realizes.trans (DDF.UnifiedReality.QuantumAndRelativity.RelativisticProvidenceAndEternity.linear_course_iff_open_path
    good rangeOK c r)⟩

/-- Complete-course covariance alone permits a reply to read a strictly later
petition on the same worldline. -/
theorem complete_worldline_counterexample {γ : ℝ → ℝ × X} (hγ : IsFutureCausalCurve G γ) :
    CompletePlan G anywhere ∧ Influences anywhere (γ 1) (γ 0) ∧
      ¬ DependsOn (fun s t => StrictEdge G (γ s) (γ t)) (anywhere (M := ℝ)) := by
  refine ⟨anywhere_complete G, anywhere_reads _ _, fun depends => ?_⟩
  have late := individual_response_requires_edge ((worldline_sequential_iff hγ _).mp depends)
    (anywhere_reads (1 : ℝ) 0)
  norm_num at late

private theorem ordered_exterior {Y : Type*} [MetricSpace Y] {g : CurvedSplitSpacetime Y}
    {T : ℝ × Y → ℝ} (hT : CauchyTime g T) {p q : ℝ × Y} (space : SpacelikePair g p q) :
    ∃ a b, T a < T b ∧ ¬ CurvedCausalLe g a b := by
  have different : p.2 ≠ q.2 := by
    intro eq
    rcases lt_trichotomy p.1 q.1 with lt | same | gt
    · have stop : (q.1, p.2) = q := Prod.ext rfl eq
      exact space.1 (stop ▸ vertical_causal g p.2 lt)
    · exact space.1 ((Prod.ext same eq) ▸ Travel.refl _)
    · have start : (q.1, p.2) = q := Prod.ext rfl eq
      exact space.2 (start ▸ vertical_causal g p.2 gt)
  let a := ((0 : ℝ), p.2)
  let b := ((0 : ℝ), q.2)
  have noAB : ¬ CurvedCausalLe g a b := fun edge => different
    (show a.2 = b.2 from congrArg Prod.snd ((travel_time edge).resolve_right (lt_irrefl _)))
  have noBA : ¬ CurvedCausalLe g b a := fun edge => different.symm
    (show b.2 = a.2 from congrArg Prod.snd ((travel_time edge).resolve_right (lt_irrefl _)))
  rcases lt_trichotomy (T a) (T b) with lt | same | gt
  · exact ⟨a, b, lt, noAB⟩
  · have d := dist_pos.mpr different
    obtain ⟨δ, hδ, close⟩ := Metric.continuousAt_iff.mp (speedBudget_continuous g).continuousAt _ d
    have gap := close (show dist (δ / 2) (0 : ℝ) < δ by simp [Real.norm_eq_abs, abs_of_pos hδ, hδ])
    have later := fibre_mono hT q.2 (half_pos hδ)
    refine ⟨a, (δ / 2, q.2), same ▸ later, fun edge => ?_⟩
    have bound := causal_distance_budget edge
    rw [Real.dist_eq] at gap
    exact (gap.not_ge ((le_abs_self _).trans' bound))
  · exact ⟨b, a, gt, noBA⟩

theorem curved_plan_classes_distinct {Y : Type*} [MetricSpace Y] {g : CurvedSplitSpacetime Y}
    {T : ℝ × Y → ℝ} (hT : CauchyTime g T) {p q} (space : SpacelikePair g p q) :
    CompletePlan g ≠ CausalOpenPlan g ∧ CompletePlan g ≠ FoliatedPlan T ∧
      CausalOpenPlan g ≠ FoliatedPlan T := by
  obtain ⟨a, b, before, exterior⟩ := ordered_exterior hT space
  have global := anywhere_complete g
  have seq : FoliatedPlan T (petitionRule fun u v => T u < T v) := petitionRule_local _
  refine ⟨fun eq => ?_, fun eq => ?_, fun eq => ?_⟩
  · rw [eq] at global
    exact exterior (individual_response_requires_edge global (anywhere_reads a b)).1
  · rw [eq] at global
    exact (lt_irrefl (T a)) (individual_response_requires_edge global (anywhere_reads a a))
  · rw [← eq] at seq
    exact exterior (individual_response_requires_edge seq (petitionRule_reads before)).1

theorem changing_foliation_changes_plans : FoliatedPlan westClock ≠ FoliatedPlan eastClock := by
  intro eq
  have allowed : FoliatedPlan westClock (petitionRule fun u v => westClock u < westClock v) :=
    petitionRule_local _
  rw [eq] at allowed
  obtain ⟨_, west, east, _⟩ := curved_andromeda
  exact lt_asymm east (individual_response_requires_edge allowed (petitionRule_reads west))

theorem horizon_excludes_individual_causal_response {E : Type*} [PseudoMetricSpace E]
    {H t₀ : ℝ} (hH : 0 < H) {P : ResponsePlan (ℝ × E)} (rule : CausalOpenPlan (deSitter E H) P)
    {observer petitioner : E} (far : Real.exp (-H * t₀) / H ≤ dist observer petitioner) :
    ∀ s ≥ t₀, ∀ t, ¬ Influences P (s, petitioner) (t, observer) := by
  intro s hs t hit
  exact curved_event_horizon_silence hH hs (dist_comm observer petitioner ▸ far) t
    (individual_response_requires_edge rule hit).1

/-- A causal evolution reads initial data only in the slice section of its past cone. -/
def InitialEvolution (G : CurvedSplitSpacetime X) {A B : Type*}
    (F : (X → A) → ℝ × X → B) : Prop :=
  ∀ f h q, (∀ z, CurvedCausalLe G (0, z) q → f z = h z) → F f q = F h q

theorem exterior_slice_ball_disjoint (p : ℝ × X) {R : ℝ}
    (radius : ∀ z, CurvedCausalLe G (0, z) p → dist z p.2 ≤ R)
    {y : X} (outside : R < dist y p.2) :
    ∃ r > 0, Disjoint (Metric.ball y r) {z | CurvedCausalLe G (0, z) p} := by
  let r := (dist y p.2 - R) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr outside)
  have far {z : X} (hz : z ∈ Metric.ball y r) : R < dist z p.2 := by
    have near : dist y z < r := dist_comm z y ▸ hz
    have triangle := dist_triangle y z p.2
    dsimp [r] at near
    linarith
  exact ⟨r, hr, Set.disjoint_left.mpr (fun z hz edge => (far hz).not_ge (radius z edge))⟩

theorem exterior_ball_tuning (p : ℝ × X) {R : ℝ}
    (radius : ∀ z, CurvedCausalLe G (0, z) p → dist z p.2 ≤ R)
    {y : X} (outside : R < dist y p.2) :
    ∃ r > 0, (Metric.ball y r).Nonempty ∧
      Disjoint (Metric.ball y r) {z | CurvedCausalLe G (0, z) p} ∧
      ∀ {A B : Type} (F : (X → A) → ℝ × X → B), InitialEvolution G F →
        ∀ f h, Set.EqOn f h (Metric.ball y r)ᶜ → ∀ q ∈ causalPast G p, F f q = F h q := by
  obtain ⟨r, hr, disjoint⟩ := exterior_slice_ball_disjoint p radius outside
  refine ⟨r, hr, ⟨y, Metric.mem_ball_self hr⟩, disjoint, ?_⟩
  intro A B F evolution f h agree q qp
  apply evolution f h q
  intro z zq
  exact agree fun hz => Set.disjoint_left.mp disjoint hz (zq.trans qp)

private theorem expanding_exterior_center (p : ℝ × ℝ) :
    ∃ y : ℝ, optical p.1 - optical 0 < dist y p.2 := by
  let R := optical p.1 - optical 0
  refine ⟨p.2 + |R| + 1, ?_⟩
  rw [Real.dist_eq, show p.2 + |R| + 1 - p.2 = |R| + 1 by ring, abs_of_pos (by positivity)]
  exact (le_abs_self R).trans_lt (lt_add_one _)

theorem expanding_open_slice_tuning (p : ℝ × ℝ) :
    ∃ y : ℝ, ∃ r > 0, (Metric.ball y r).Nonempty ∧
      Disjoint (Metric.ball y r) {z | CurvedCausalLe expandingPlane (0, z) p} ∧
      ∀ {A B : Type} (F : (ℝ → A) → ℝ × ℝ → B), InitialEvolution expandingPlane F →
        ∀ f h, Set.EqOn f h (Metric.ball y r)ᶜ → ∀ q ∈ causalPast expandingPlane p, F f q = F h q := by
  obtain ⟨y, outside⟩ := expanding_exterior_center p
  exact ⟨y, exterior_ball_tuning p (fun z => (optical_causal_iff optical_plane (0, z) p).mp) outside⟩

/-- A spatial ball of petitions placed on the time-zero slice. -/
def sliceBall (y : X) (r : ℝ) : Set (ℝ × X) := Prod.mk 0 '' Metric.ball y r

/-- Replace the petition history inside B by any fresh history. Every causal
reply throughout the observer's past keeps its truth value. -/
def PreservesPastResponses (G : CurvedSplitSpacetime X) (p : ℝ × X) (B : Set (ℝ × X)) : Prop :=
  ∀ P, CausalOpenPlan G P → ∀ (H fresh : Set (ℝ × X)), ∀ q ∈ causalPast G p,
    P ((H \ B) ∪ (fresh ∩ B)) q ↔ P H q

private theorem exterior_preserves_responses {p : ℝ × X} {B : Set (ℝ × X)}
    (outside : Disjoint B (causalPast G p)) : PreservesPastResponses G p B := by
  intro P rule H fresh q qp
  apply rule
  intro z edge
  have off : z ∉ B := fun hz => Set.disjoint_left.mp outside hz (edge.1.trans qp)
  simp [off]

private theorem sliceBall_disjoint_past {p : ℝ × X} {y : X} {r : ℝ}
    (outside : Disjoint (Metric.ball y r) {z | CurvedCausalLe G (0, z) p}) :
    Disjoint (sliceBall y r) (causalPast G p) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ zp
  exact Set.disjoint_left.mp outside hz zp

/-- Choose the side of the second cone facing away from the first observer.
Non-reachability gives a strict gap between their time-zero optical intervals. -/
private theorem separating_slice_ball (p e : ℝ × ℝ) (he : 0 < e.1) (outside : ¬ CurvedCausalLe expandingPlane e p) :
    ∃ y : ℝ, ∃ r > 0, sliceBall y r ⊆ causalPast expandingPlane e ∧
      Disjoint (sliceBall y r) (causalPast expandingPlane p) := by
  let R := optical p.1 - optical 0
  let S := optical e.1 - optical 0
  have hS : 0 < S := sub_pos.mpr (optical_strictMono optical_plane he)
  have gap := lt_of_not_ge (fun bound => outside ((optical_causal_iff optical_plane _ _).mpr bound))
  have room : R - dist e.2 p.2 < S := by dsimp [R, S]; linarith only [gap]
  obtain ⟨d, dlo, dhi⟩ := exists_between (max_lt hS room)
  have hd := (le_max_left _ _).trans_lt dlo
  have margin := (le_max_right _ _).trans_lt dlo
  obtain ⟨y, dy, far⟩ : ∃ y : ℝ, dist y e.2 = d ∧ R < dist y p.2 := by
    rw [Real.dist_eq] at margin
    rcases le_total p.2 e.2 with right | left
    · rw [abs_of_nonneg (sub_nonneg.mpr right)] at margin
      refine ⟨e.2 + d, ?_, ?_⟩
      · simp [abs_of_pos hd]
      · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr left)] at margin
      refine ⟨e.2 - d, ?_, ?_⟩
      · simp [abs_of_pos hd]
      · rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith
  obtain ⟨r, hr, disjoint⟩ := exterior_slice_ball_disjoint p (G := expandingPlane) (R := R)
    (fun z => (optical_causal_iff optical_plane (0, z) p).mp) far
  let ρ := min r (S - d)
  refine ⟨y, ρ, lt_min hr (sub_pos.mpr dhi), ?_,
    sliceBall_disjoint_past (disjoint.mono_left (Metric.ball_subset_ball (min_le_left ..)))⟩
  rintro _ ⟨z, hz, rfl⟩
  apply (optical_causal_iff optical_plane _ _).mpr
  have near := (Metric.mem_ball.mp hz).trans_le (min_le_right r (S - d))
  have tri := dist_triangle z y e.2
  rw [dy] at tri
  change dist z e.2 ≤ S
  linarith

/-- Free replacement on the exterior ball preserves all causal replies in
the first past. For any positive-time event outside that past, an entire
ball can switch on its strict-past petition rule while preserving those replies. -/
theorem expanding_exterior_ball_toggles_causal_plan (p : ℝ × ℝ) :
    (∃ y : ℝ, ∃ r > 0, Disjoint (sliceBall y r) (causalPast expandingPlane p) ∧
      PreservesPastResponses expandingPlane p (sliceBall y r)) ∧
    ∀ e : ℝ × ℝ, 0 < e.1 → ¬ CurvedCausalLe expandingPlane e p →
      ∃ y : ℝ, ∃ r > 0, sliceBall y r ⊆ causalPast expandingPlane e ∧
        Disjoint (sliceBall y r) (causalPast expandingPlane p) ∧
        PreservesPastResponses expandingPlane p (sliceBall y r) ∧
        petitionRule (StrictEdge expandingPlane) (sliceBall y r) e ∧
        ¬ petitionRule (StrictEdge expandingPlane) ∅ e := by
  constructor
  · obtain ⟨y, outside⟩ := expanding_exterior_center p
    obtain ⟨r, hr, disjoint⟩ := exterior_slice_ball_disjoint p
      (fun z => (optical_causal_iff optical_plane (0, z) p).mp) outside
    have off := sliceBall_disjoint_past disjoint
    exact ⟨y, r, hr, off, exterior_preserves_responses off⟩
  · intro e he outside
    obtain ⟨y, r, hr, inside, disjoint⟩ := separating_slice_ball p e he outside
    have center : (0, y) ∈ sliceBall y r := ⟨y, Metric.mem_ball_self hr, rfl⟩
    exact ⟨y, r, hr, inside, disjoint, exterior_preserves_responses disjoint,
      ⟨(0, y), center, inside center, fun eq => he.ne (congrArg Prod.fst eq)⟩,
      fun ⟨_, impossible, _⟩ => impossible⟩

/-- Explicit gluing of arbitrary boundary values on an entire open ball. -/
theorem freely_prescribe_initial_data (p : ℝ × ℝ) :
    ∃ y : ℝ, ∃ r > 0, (Metric.ball y r).Nonempty ∧
      Disjoint (Metric.ball y r) {z | CurvedCausalLe expandingPlane (0, z) p} ∧
      ∀ {A : Type} (old fresh : ℝ → A), ∃ patched : ℝ → A,
        Set.EqOn patched fresh (Metric.ball y r) ∧ Set.EqOn patched old (Metric.ball y r)ᶜ ∧
        ∀ {B : Type} (F : (ℝ → A) → ℝ × ℝ → B), InitialEvolution expandingPlane F →
          ∀ q ∈ causalPast expandingPlane p, F patched q = F old q := by
  classical
  obtain ⟨y, r, hr, nonempty, disjoint, tune⟩ := expanding_open_slice_tuning p
  refine ⟨y, r, hr, nonempty, disjoint, fun {_} old fresh => ?_⟩
  let S := Metric.ball y r
  let patched := S.piecewise fresh old
  have off : EqOn patched old Sᶜ := fun z hz => S.piecewise_eq_of_notMem fresh old (show z ∉ S from hz)
  exact ⟨patched, fun z hz => S.piecewise_eq_of_mem fresh old hz, off,
    fun {_} F causal => tune F causal patched old off⟩

/-- A comoving observer in the expanding plane actually measures the coordinate
time as proper time. -/
theorem comoving_proper_time (x : ℝ) : ProperTimeWorldline expandingPlane (fun t => (t, x)) where
  toIsFutureCausalCurve := (vertical_inextendible expandingPlane x).toIsFutureCausalCurve
  regular := contDiff_id.prodMk contDiff_const
  unitTimelike s := by
    have d : HasDerivAt (fun t : ℝ => (t, x)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    simp [d.deriv, intervalForm, deSitter]

theorem comoving_attains_dilation (x : ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, ProperTimeWorldline expandingPlane γ ∧ (∀ s, (γ s).2 = x) ∧
      ∀ s t, t - s = expandingPlane.lapseMax * ((γ t).1 - (γ s).1) := by
  refine ⟨fun s => (s, x), comoving_proper_time x, fun _ => rfl, fun s t => ?_⟩
  exact (one_mul (t - s)).symm

/-- Exact observer past: the limiting null radius is reached only at infinite
reception time. The emission clock reading is unrestricted. -/
theorem observer_past_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ} (hH : 0 < H) (t t₀ : ℝ) (x y : E) :
    (∃ s ≥ t₀, CurvedCausalLe (deSitter E H) (t, x) (s, y)) ↔
      dist x y < Real.exp (-H * t) / H := by
  constructor
  · rintro ⟨s, _, edge⟩
    exact lt_of_not_ge fun far => curved_event_horizon_silence hH le_rfl far s edge
  · intro within
    have decay : Tendsto (fun s : ℝ => Real.exp (-H * s) / H) atTop (𝓝 0) := by
      have grow := (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_mul_atTop hH
      simpa [Function.comp_def, neg_mul] using
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)).div_const H
    have accept := decay.eventually (gt_mem_nhds (sub_pos.mpr within))
    obtain ⟨s, low, small⟩ := ((eventually_ge_atTop t₀).and accept).exists
    refine ⟨s, low, (optical_causal_iff (deSitter_optical E hH) _ _).mpr ?_⟩
    change dist x y ≤ -(Real.exp (-H * s) / H) - -(Real.exp (-H * t) / H)
    change Real.exp (-H * s) / H < Real.exp (-H * t) / H - dist x y at small
    linarith

theorem earlier_emission_reaches_observer :
    Real.exp (-(1 : ℝ) * 0) / 1 < dist (2 : ℝ) 0 ∧
    CurvedCausalLe expandingPlane (-Real.log 4, 2) (0, 0) := by
  constructor
  · norm_num [Real.dist_eq]
  · rw [optical_causal_iff optical_plane]
    norm_num [conformalTime, Real.dist_eq, Real.exp_log]

/-- A pseudometric alone can identify two spatial points topologically.
Continuous real clocks then agree on a pair of distinct simultaneous events. -/
inductive TwoSites | left | right

private instance : Finite TwoSites :=
  Finite.of_injective (fun s : TwoSites => match s with | .left => false | .right => true)
    (by intro a b h; cases a <;> cases b <;> simp_all)

instance : PseudoMetricSpace TwoSites :=
  PseudoMetricSpace.induced (fun _ : TwoSites => (0 : ℝ)) inferInstance

theorem pseudometric_clocks_do_not_separate :
    let p : ℝ × TwoSites := (0, .left)
    let q : ℝ × TwoSites := (0, .right)
    ¬ CurvedCausalLe (deSitter TwoSites 1) p q ∧ ∀ T : ℝ × TwoSites → ℝ, Continuous T → T p = T q := by
  dsimp only
  constructor
  · intro edge
    rcases travel_time edge with eq | lt
    · cases eq
    exact (lt_irrefl _ lt)
  · intro T h
    have near : Inseparable ((0 : ℝ), TwoSites.left) ((0 : ℝ), TwoSites.right) := by
      apply Metric.inseparable_iff.mpr
      change max (dist (0 : ℝ) 0) (dist (0 : ℝ) 0) = 0
      simp
    exact (near.map h).eq

private theorem sites_causal (p q : ℝ × TwoSites) :
    CurvedCausalLe (deSitter TwoSites 1) p q ↔ p = q ∨ p.1 < q.1 := by
  refine ⟨travel_time, ?_⟩
  rintro (rfl | h)
  · exact Travel.refl _
  let x := fun s : ℝ => if s = p.1 then p.2 else q.2
  have zero (a b : TwoSites) : dist a b = 0 := dist_self (0 : ℝ)
  have lip : LipschitzWith 1 x := LipschitzWith.of_dist_le_mul (fun u v => by simp [zero])
  have arc : CausalTrack (deSitter TwoSites 1) 1 x p.1 q.1 := by
    refine ⟨h, lip.continuous.continuousOn, fun u v _ huv _ => ?_⟩
    rw [zero, one_mul]
    exact intervalIntegral.integral_nonneg_of_forall huv fun z => (lightSpeed_pos _ (z, x z)).le
  have hp : (p.1, x p.1) = p := by simp [x]
  have hq : (q.1, x q.1) = q := by simp [x, h.ne']
  exact hp ▸ hq ▸ Travel.arc arc

/-- Even compact causal diamonds do not separate points in a non-Hausdorff
pseudometric topology. A genuine spatial manifold supplies that extra structure. -/
theorem pseudometric_compact_diamonds : GloballyHyperbolic (deSitter TwoSites 1) := by
  refine ⟨fun _ _ => curvedCausalLe_antisymm, fun p q => ?_⟩
  have proj : Isometry (Prod.fst : ℝ × TwoSites → ℝ) := Isometry.of_dist_eq fun z w => by
    change dist z.1 w.1 = max (dist z.1 w.1) (dist (0 : ℝ) 0)
    simp
  rw [proj.isUniformInducing.isInducing.isCompact_iff]
  by_cases pq : CurvedCausalLe (deSitter TwoSites 1) p q
  · suffices eq : Prod.fst '' (causalFuture (deSitter TwoSites 1) p ∩ causalPast (deSitter TwoSites 1) q) =
        Icc p.1 q.1 by rw [eq]; exact isCompact_Icc
    ext s
    constructor
    · rintro ⟨z, ⟨pz, zq⟩, rfl⟩
      exact ⟨(travel_time pz).elim (fun e => (congrArg Prod.fst e).le) LT.lt.le,
        (travel_time zq).elim (fun e => (congrArg Prod.fst e).le) LT.lt.le⟩
    · rintro ⟨ps, sq⟩
      rcases ps.eq_or_lt with eq | lt
      · exact ⟨p, ⟨Travel.refl _, pq⟩, eq⟩
      rcases sq.eq_or_lt with eq | gt
      · exact ⟨q, ⟨pq, Travel.refl _⟩, eq.symm⟩
      exact ⟨(s, p.2), ⟨(sites_causal ..).mpr (.inr lt), (sites_causal ..).mpr (.inr gt)⟩, rfl⟩
  · have empty : causalFuture (deSitter TwoSites 1) p ∩ causalPast (deSitter TwoSites 1) q = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => pq (h.1.trans h.2)
    simp [empty]

theorem pseudometric_clock_order_counterexample :
    let g := deSitter TwoSites 1
    GloballyHyperbolic g ∧ CauchyTime g Prod.fst ∧
      ∃ p q, ¬ CurvedCausalLe g p q ∧ ∀ T, CauchyTime g T → T p = T q := by
  refine ⟨pseudometric_compact_diamonds, coordinate_cauchy_time _, (0, .left), (0, .right),
    pseudometric_clocks_do_not_separate.1, fun T h => ?_⟩
  exact pseudometric_clocks_do_not_separate.2 T h.continuous

/-- The strict curved edge recovers the physical relation in the existing
three-dimensional flat response framework when the expansion rate vanishes. -/
theorem flat_response_specialization (P : DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons.Plan31) :
    CausalOpenPlan (deSitter DDF.Physics.SpacetimeCausalityAndRelativity.Space3 0) P ↔
      DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons.DependsOn31
        DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons.CausalFuture31 P := by
  let g := deSitter DDF.Physics.SpacetimeCausalityAndRelativity.Space3 0
  have h : OpticalTime g id := ⟨contDiff_id, fun p => by
    simpa [g, lightSpeed, deSitter] using hasDerivAt_id p.1⟩
  have relation : StrictEdge g = DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons.CausalFuture31 := by
    funext p q
    apply propext
    change StrictEdge g p q ↔ DDF.Physics.SpacetimeCausalityAndRelativity.CausalFuture p q
    rw [DDF.Physics.SpacetimeCausalityAndRelativity.causalFuture_iff_time_and_le]
    constructor
    · rintro ⟨edge, ne⟩
      exact ⟨(travel_time edge).resolve_left ne, (optical_causal_iff h _ _).mp edge⟩
    · rintro ⟨time, bound⟩
      exact ⟨(optical_causal_iff h _ _).mpr bound, fun eq => time.ne (congrArg Prod.fst eq)⟩
  change DependsOn (StrictEdge g) P ↔ _
  rw [relation]
  rfl

/-! ## Obstruction to a Minkowski isometric immersion

In a flat target the coordinate spatial lines of a static split with spatial
coefficient one have zero acceleration. Symmetry of the Hessian then forces
their mixed derivative to agree on each whole spatial slice. The lapse has
a stationary point and a point with nonzero derivative on that slice.
-/

abbrev Plane := ℝ × ℝ
def minkowskiPair (u v : Plane) := u.2 * v.2 - u.1 * v.1

private theorem minkowskiPair_comm (u v : Plane) : minkowskiPair u v = minkowskiPair v u := by
  simp only [minkowskiPair, mul_comm]

private theorem orthogonal_to_frame {u v z : Plane} {a : ℝ} (ha : 0 < a)
    (hu : minkowskiPair u u = -a ^ 2) (hv : minkowskiPair v v = 1)
    (h : minkowskiPair u v = 0) (zu : minkowskiPair z u = 0) (zv : minkowskiPair z v = 0) :
    z = 0 := by
  simp only [minkowskiPair] at hu hv h zu zv
  let D := u.1 * v.2 - u.2 * v.1
  have det : D ^ 2 = a ^ 2 := by
    calc
      _ = (u.2 * v.2 - u.1 * v.1) ^ 2 - (u.2 * u.2 - u.1 * u.1) * (v.2 * v.2 - v.1 * v.1) := by
        dsimp [D]; ring
      _ = _ := by rw [h, hu, hv]; ring
  have ne : D ≠ 0 := fun eq => by rw [eq] at det; nlinarith
  have x : z.1 * D = 0 := by dsimp [D]; linear_combination u.2 * zv - v.2 * zu
  have y : z.2 * D = 0 := by dsimp [D]; linear_combination u.1 * zv - v.1 * zu
  exact Prod.ext ((mul_eq_zero.mp x).resolve_right ne) ((mul_eq_zero.mp y).resolve_right ne)

private theorem minkowskiPair_derivative {f g : ℝ → Plane} {v w : Plane} {r : ℝ}
    (df : HasDerivAt f v r) (dg : HasDerivAt g w r) :
    HasDerivAt (fun s => minkowskiPair (f s) (g s))
      (minkowskiPair v (g r) + minkowskiPair (f r) w) r := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have derivPair := ((sndL.hasFDerivAt.comp_hasDerivAt r df).mul
    (sndL.hasFDerivAt.comp_hasDerivAt r dg)).sub ((fstL.hasFDerivAt.comp_hasDerivAt r df).mul
    (fstL.hasFDerivAt.comp_hasDerivAt r dg))
  apply derivPair.congr_deriv
  simp [minkowskiPair, fstL, sndL]
  ring

private theorem const_pair_derivative {f g : ℝ → Plane} {v w : Plane} {r c : ℝ}
    (df : HasDerivAt f v r) (dg : HasDerivAt g w r) (constant : ∀ s, minkowskiPair (f s) (g s) = c) :
    minkowskiPair v (g r) + minkowskiPair (f r) w = 0 := by
  have d := (minkowskiPair_derivative df dg).deriv
  rw [show (fun s => minkowskiPair (f s) (g s)) = fun _ => c from funext constant, deriv_const] at d
  exact d.symm

theorem inhomogeneous_no_flat_isometry :
    ¬ ∃ F : (ℝ × ℝ) → ℝ × ℝ, ContDiff ℝ ∞ F ∧
      ∀ p v w, minkowskiPair (fderiv ℝ F p v) (fderiv ℝ F p w) =
        inhomogeneousLapse.scale p.1 ^ 2 * v.2 * w.2 - inhomogeneousLapse.lapse p ^ 2 * v.1 * w.1 := by
  rintro ⟨F, smooth, isom⟩
  let e : Plane := (1, 0)
  let n : Plane := (0, 1)
  let J (p : Plane) (w : Plane) := fderiv ℝ F p w
  let Hess (p : Plane) (v w : Plane) := fderiv ℝ (fderiv ℝ F) p v w
  have mixed (p : Plane) : Hess p n e = Hess p e n :=
    smooth.contDiffAt.isSymmSndFDerivAt (by simp) n e
  have dJ (p w : Plane) : HasFDerivAt (fun q => J q w) ((fderiv ℝ (fderiv ℝ F) p).flip w) p := by
    have df := (smooth.fderiv_right (m := 1) (by simp)).differentiable (by simp) p
    simpa using df.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
  have dx (t x : ℝ) (w : Plane) : HasDerivAt (fun z => J (t, z) w) (Hess (t, x) n w) x :=
    (dJ (t, x) w).comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have dt (t x : ℝ) (w : Plane) : HasDerivAt (fun z => J (z, x) w) (Hess (t, x) e w) t := by
    have axis : HasDerivAt (fun z : ℝ => (z, x)) e t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (dJ (t, x) w).comp_hasDerivAt t axis
  have T (p : Plane) : minkowskiPair (J p e) (J p e) = -(2 + Real.sin p.2) ^ 2 := by
    simpa [J, e, inhomogeneousLapse] using isom p e e
  have S (p : Plane) : minkowskiPair (J p n) (J p n) = 1 := by
    simpa [J, n, inhomogeneousLapse] using isom p n n
  have O (p : Plane) : minkowskiPair (J p n) (J p e) = 0 := by
    simpa [J, e, n, inhomogeneousLapse] using isom p n e
  have perp (p : Plane) (w : Plane) (wn : minkowskiPair w (J p n) = 0)
      (we : minkowskiPair w (J p e) = 0) : w = 0 :=
    orthogonal_to_frame (by linarith [Real.neg_one_le_sin p.2]) (T p) (S p)
      ((minkowskiPair_comm ..).trans (O p)) we wn
  have mixNormal (t x : ℝ) : minkowskiPair (Hess (t, x) n e) (J (t, x) n) = 0 := by
    rw [mixed]
    have h := const_pair_derivative (dt t x n) (dt t x n) (fun r => S (r, x))
    rw [minkowskiPair_comm (J (t, x) n)] at h
    linarith
  have straight (t x : ℝ) : Hess (t, x) n n = 0 := by
    apply perp
    · have h := const_pair_derivative (dx t x n) (dx t x n) (fun r => S (t, r))
      rw [minkowskiPair_comm (J (t, x) n)] at h
      linarith
    · have h := const_pair_derivative (dx t x n) (dx t x e) (fun r => O (t, r))
      rw [minkowskiPair_comm (J (t, x) n), mixNormal, add_zero] at h
      exact h
  let b := Real.pi / 2
  have fixedNormals (t x : ℝ) : J (t, x) n = J (t, b) n :=
    is_const_of_deriv_eq_zero (fun r => (dx t r n).differentiableAt)
      (fun r => (dx t r n).deriv.trans (straight t r)) x b
  have mixFixed (t x : ℝ) : Hess (t, x) n e = Hess (t, b) n e := by
    rw [mixed, mixed (t, b), ← (dt t x n).deriv, ← (dt t b n).deriv]
    exact congrArg (fun f : ℝ → Plane => deriv f t) (funext fun r => fixedNormals r x)
  have rate (t x : ℝ) : 2 * minkowskiPair (Hess (t, x) n e) (J (t, x) e) =
      -(2 * (2 + Real.sin x) * Real.cos x) := by
    have d := (minkowskiPair_derivative (dx t x e) (dx t x e)).deriv
    rw [show (fun z => minkowskiPair (J (t, z) e) (J (t, z) e)) =
        fun z => -(2 + Real.sin z) ^ 2 from funext fun z => T (t, z),
      minkowskiPair_comm (J (t, x) e)] at d
    have slope := ((((Real.hasDerivAt_sin x).const_add 2).pow 2).neg).deriv
    change deriv (fun z : ℝ => -(2 + Real.sin z) ^ 2) x = _ at slope
    rw [slope] at d
    norm_num at d
    linarith only [d]
  have rest : Hess (0, b) n e = 0 := by
    apply perp _ _ (mixNormal 0 b)
    have h := rate 0 b
    simp [b] at h
    exact h
  have moving := rate 0 0
  rw [mixFixed 0 0, rest] at moving
  norm_num [minkowskiPair] at moving

/-- A nonexpanding spatial projection preserves causal propagation when both
metrics have the same local optical speed along the projection. -/
theorem project_causal {Y : Type*} [PseudoMetricSpace Y] {g : CurvedSplitSpacetime Y}
    {f : X → Y} (lip : LipschitzWith 1 f)
    (speed : ∀ t x, lightSpeed G (t, x) = lightSpeed g (t, f x)) {p q : ℝ × X}
    (edge : CurvedCausalLe G p q) : CurvedCausalLe g (p.1, f p.2) (q.1, f q.2) := by
  induction edge with
  | refl => exact Travel.refl _
  | @arc s t x arc =>
    apply Travel.arc (x := fun r => f (x r))
    refine ⟨arc.future, lip.continuous.comp_continuousOn arc.continuousOn, fun a b ha hab hb => ?_⟩
    have le : dist (f (x a)) (f (x b)) ≤ dist (x a) (x b) := by simpa using lip.dist_le_mul (x a) (x b)
    exact le.trans (by simpa only [speed] using arc.travel a b ha hab hb)
  | trans _ _ ih jk => exact ih.trans jk

/-- A shortest lift to the universal cover realizes the optical bound on the
circle. This includes rays ending at the antipode. -/
theorem circle_optical_causality {H : ℝ} (hH : 0 < H) (p q : ℝ × AddCircle (1 : ℝ)) :
    CurvedCausalLe (deSitter (AddCircle (1 : ℝ)) H) p q ↔
      dist p.2 q.2 ≤ conformalTime H q.1 - conformalTime H p.1 := by
  constructor
  · intro edge
    simpa using optical_travel_bound (deSitter_optical _ hH) edge
  · intro bound
    let rep := AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (p.2 - q.2)
    have small : |(rep : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨rep.property.1, by linarith [rep.property.2]⟩
    have repr : ((rep : ℝ) : AddCircle (1 : ℝ)) = p.2 - q.2 := AddCircle.coe_equivIco ..
    have normed : ‖((rep : ℝ) : AddCircle (1 : ℝ))‖ = |(rep : ℝ)| :=
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using small)
    have hd : dist (rep : ℝ) 0 = dist p.2 q.2 := by
      rw [dist_zero_right, Real.norm_eq_abs, ← normed, repr, dist_eq_norm_sub]
    have lifted : CurvedCausalLe (deSitter ℝ H) (p.1, (rep : ℝ)) (q.1, 0) :=
      (optical_causal_iff (deSitter_optical ℝ hH) _ _).mpr (hd ▸ bound)
    have lip : LipschitzWith 1 (fun u : ℝ => q.2 + (u : AddCircle (1 : ℝ))) := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      simp only [NNReal.coe_one, one_mul, dist_eq_norm_sub, add_sub_add_left_eq_sub]
      exact QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := u - v)
    have start : q.2 + ((rep : ℝ) : AddCircle (1 : ℝ)) = p.2 := by rw [repr]; abel
    have projected := project_causal (g := deSitter (AddCircle (1 : ℝ)) H) lip (fun _ _ => rfl) lifted
    simpa only [start, AddCircle.coe_zero, add_zero] using projected

theorem expanding_circle_globally_hyperbolic {H : ℝ} (hH : 0 < H) :
    GloballyHyperbolic (deSitter (AddCircle (1 : ℝ)) H) :=
  globally_hyperbolic_of_distance_cones (deSitter_optical ℝ hH).smooth.continuous (circle_optical_causality hH)

/-- The past cone covers a compact spatial circle of circumference one when
the conformal lookback reaches one half, including the antipodal null ray. -/
theorem finite_radius_counterexample :
    let g := deSitter (AddCircle (1 : ℝ)) 1
    let p : ℝ × AddCircle (1 : ℝ) := (Real.log 2, 0)
    GloballyHyperbolic g ∧ CauchySurface g {z | z.1 = 0} ∧ optical p.1 - optical 0 = 1 / 2 ∧
      (∀ z, CurvedCausalLe g (0, z) p) ∧
      ¬ ∃ y, ∃ r > 0, Disjoint (Metric.ball y r) {z | CurvedCausalLe g (0, z) p} := by
  intro g p
  have half : optical p.1 - optical 0 = 1 / 2 := by
    norm_num [p, conformalTime, Real.exp_neg, Real.exp_log]
  have covers (z : AddCircle (1 : ℝ)) : CurvedCausalLe g (0, z) p := by
    apply (circle_optical_causality zero_lt_one _ _).mpr
    change dist z 0 ≤ optical p.1 - optical 0
    rw [half, dist_zero_right]
    simpa using (AddCircle.norm_le_half_period 1 (x := z) one_ne_zero)
  refine ⟨expanding_circle_globally_hyperbolic zero_lt_one, cauchy_level (coordinate_cauchy_time g) 0,
    half, covers, ?_⟩
  rintro ⟨y, r, hr, disj⟩
  exact Set.disjoint_left.mp disj (Metric.mem_ball_self hr) (covers y)

/-- Each failure of comparison gives a clock with the opposite strict reading.
Applying the separation result in both directions changes admissibility at the
same pair of physical events. -/
theorem spacelike_reverses_admissibility {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : CurvedSplitSpacetime E}
    (sep : ∀ a b, CurvedCausalLe g a b ↔ ∀ T, IsCauchyTemporal g T → T a ≤ T b)
    {p q : ℝ × E} (apart : SpacelikePair g p q) :
    ∃ T₁ T₂, IsCauchyTemporal g T₁ ∧ IsCauchyTemporal g T₂ ∧
      T₁ p < T₁ q ∧ T₂ q < T₂ p ∧ FoliatedPlan T₁ ≠ FoliatedPlan T₂ := by
  have reverse {a b : ℝ × E} (no : ¬ CurvedCausalLe g a b) :
      ∃ T, IsCauchyTemporal g T ∧ T b < T a := by
    by_contra! absent
    exact no ((sep a b).mpr absent)
  obtain ⟨T₁, h₁, lt₁⟩ := reverse apart.2
  obtain ⟨T₂, h₂, lt₂⟩ := reverse apart.1
  refine ⟨T₁, T₂, h₁, h₂, lt₁, lt₂, fun eq => ?_⟩
  have rule : FoliatedPlan T₁ (petitionRule fun u v => T₁ u < T₁ v) := petitionRule_local _
  rw [eq] at rule
  exact lt_asymm lt₂ (individual_response_requires_edge rule (petitionRule_reads lt₁))

/-- Every temporal foliation must authorize an individual influence. Clock
separation recovers its causal edge and rules out even a self-dependency. -/
theorem all_temporal_foliated_influences_causal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : CurvedSplitSpacetime E}
    (sep : ∀ a b, CurvedCausalLe g a b ↔ ∀ T, IsCauchyTemporal g T → T a ≤ T b)
    {P : ResponsePlan (ℝ × E)} (rule : ∀ T, IsCauchyTemporal g T → FoliatedPlan T P)
    {p e} (hit : Influences P p e) : StrictEdge g p e := by
  have strict T (ht : IsCauchyTemporal g T) : T p < T e := individual_response_requires_edge (rule T ht) hit
  refine ⟨(sep p e).mpr (fun T ht => (strict T ht).le), ?_⟩
  rintro rfl
  have backwards := (sep (p.1 + 1, p.2) p).mpr fun T ht => ((strict T ht).false).elim
  rcases travel_time backwards with eq | lt
  · have bad : p.1 + 1 = p.1 := congrArg Prod.fst eq
    linarith
  · change p.1 + 1 < p.1 at lt
    linarith

/-- The physical radius used to exclude an individual dependency can be given
directly as a Lebesgue integral of the reciprocal scale factor. -/
theorem integral_horizon_excludes_response {H t₀ : ℝ} (hH : 0 < H)
    {P : ResponsePlan (ℝ × ℝ)} (rule : CausalOpenPlan (deSitter ℝ H) P) {x y : ℝ}
    (far : (∫ s in Ioi t₀, 1 / (deSitter ℝ H).scale s) ≤ dist x y) :
    ∀ s ≥ t₀, ∀ t, ¬ Influences P (s, y) (t, x) := by
  rw [deSitter_horizon_integral hH] at far
  exact horizon_excludes_individual_causal_response hH rule far

/-! ## Spatially varying optical speed

A change of spatial coordinate acts by its derivative on the causal speed
bound. The argument uses absolute continuity, so it applies to every metric
causal arc, including those with corners.
-/

private theorem track_absolute_continuity {g : CurvedSplitSpacetime ℝ} {x : ℝ → ℝ} {a b : ℝ}
    (arc : CausalTrack g 1 x a b) : AbsolutelyContinuousOnInterval x a b := by
  have cont : ContinuousOn (fun s => lightSpeed g (s, x s)) (Icc a b) :=
    (lightSpeed_continuous g).comp_continuousOn (continuousOn_id.prodMk arc.continuousOn)
  obtain ⟨K, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have est {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      dist (x s) (x t) ≤ K.toNNReal * dist s t := by
    have c := (cont.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc (μ := volume) hst
    have integral := intervalIntegral.integral_mono_on hst c (intervalIntegrable_const (c := (K.toNNReal : ℝ)))
      (fun r hr => (le_abs_self _).trans ((bound r (Icc_subset_Icc hs ht hr)).trans (Real.le_coe_toNNReal K)))
    rw [intervalIntegral.integral_const, smul_eq_mul] at integral
    have travel := arc.travel s t hs hst ht
    rw [one_mul] at travel
    rw [Real.dist_eq s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
    exact travel.trans integral
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K.toNNReal)
  rw [uIcc_of_le arc.future.le]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rcases le_total s t with h | h
  · exact est hs.1 h ht.2
  · rw [dist_comm, dist_comm s]
    exact est ht.1 h hs.2

private theorem track_deriv_bound {g : CurvedSplitSpacetime ℝ} {x : ℝ → ℝ} {a b u : ℝ}
    (arc : CausalTrack g 1 x a b) (hu : u ∈ Ioo a b) (dx : DifferentiableAt ℝ x u) :
    |deriv x u| ≤ lightSpeed g (u, x u) := by
  let c := fun s : ℝ => lightSpeed g (s, x s)
  have cont : ContinuousOn c (Icc a b) := (lightSpeed_continuous g).comp_continuousOn
    (continuousOn_id.prodMk arc.continuousOn)
  let f := IccExtend arc.future.le (fun s : Icc a b => c s)
  have hf : Continuous f := (continuous_IccExtend_iff ..).mpr cont.domRestrict
  have agrees (s : ℝ) (hs : s ∈ Icc a b) : f s = c s := IccExtend_of_mem _ _ hs
  let A := fun t => ∫ z in 0..t, f z
  have est {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      |x t - x s| ≤ A t - A s := by
    have travel := arc.travel s t hs.1 hst ht.2
    rw [one_mul, dist_comm, Real.dist_eq] at travel
    rw [show A t - A s = ∫ z in s..t, f z from intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    exact travel.trans_eq (intervalIntegral.integral_congr fun z hz =>
      (agrees z (Icc_subset_Icc hs.1 ht.2 (uIcc_of_le hst ▸ hz))).symm)
  have plus : MonotoneOn (A + x) (Icc a b) := fun s hs t ht hst => by
    have bound := (abs_le.mp (est hs ht hst)).1
    change A s + x s ≤ A t + x t
    linarith
  have minus : MonotoneOn (A - x) (Icc a b) := fun s hs t ht hst => by
    have bound := (abs_le.mp (est hs ht hst)).2
    change A s - x s ≤ A t - x t
    linarith
  have dA : HasDerivAt A (c u) u := (agrees u (Ioo_subset_Icc_self hu)) ▸
    (hf.integral_hasStrictDerivAt 0 u).hasDerivAt
  have nh := Icc_mem_nhds hu.1 hu.2
  have low := plus.derivWithin_nonneg (x := u)
  have high := minus.derivWithin_nonneg (x := u)
  rw [derivWithin_of_mem_nhds nh, (dA.add dx.hasDerivAt).deriv] at low
  rw [derivWithin_of_mem_nhds nh, (dA.sub dx.hasDerivAt).deriv] at high
  change |deriv x u| ≤ c u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem causal_spatial_change {g h : CurvedSplitSpacetime ℝ} {B : ℝ → ℝ}
    {K : ℝ≥0} (lip : LipschitzWith K B) (diff : Differentiable ℝ B)
    (rate : ∀ p, |deriv B p.2| * lightSpeed g p = lightSpeed h (p.1, B p.2))
    {p q : ℝ × ℝ} (edge : CurvedCausalLe g p q) : CurvedCausalLe h (p.1, B p.2) (q.1, B q.2) := by
  induction edge with
  | refl => exact Travel.refl _
  | @arc a b x arc =>
    have ac := track_absolute_continuity arc
    have acB := lip.comp_absolutelyContinuousOnInterval ac
    have regular := lip.continuous.comp_continuousOn arc.continuousOn
    refine Travel.arc (x := B ∘ x) ⟨arc.future, regular, fun s t has hst htb => ?_⟩
    have sub := Icc_subset_Icc has htb
    have acSub := acB.mono (show uIcc s t ⊆ uIcc a b by simpa [uIcc_of_le hst, uIcc_of_le arc.future.le] using sub)
    have c : ContinuousOn (fun u => lightSpeed h (u, B (x u))) (Icc s t) :=
      (lightSpeed_continuous h).comp_continuousOn (continuousOn_id.prodMk (regular.mono sub))
    rw [one_mul, dist_comm, Real.dist_eq, ← acSub.integral_deriv_eq_sub]
    apply (intervalIntegral.abs_integral_le_integral_abs hst).trans
    apply intervalIntegral.integral_mono_ae_restrict hst acSub.intervalIntegrable_deriv.abs
      (c.intervalIntegrable_of_Icc hst)
    rw [← restrict_Ioo_eq_restrict_Icc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [ac.ae_differentiableAt] with r dx hr
    have inner : r ∈ Ioo a b := ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩
    have dr := dx (uIcc_of_le arc.future.le ▸ Ioo_subset_Icc_self inner)
    change |deriv (B ∘ x) r| ≤ lightSpeed h (r, B (x r))
    rw [deriv_comp r (diff _) dr, abs_mul, ← rate (r, x r)]
    exact mul_le_mul_of_nonneg_left (track_deriv_bound arc inner dr) (abs_nonneg _)
  | trans _ _ ih jk => exact ih.trans jk

/-- Optical spatial distance on the static slice, measured by the inverse lapse. -/
def staticDistance (x : ℝ) : ℝ := ∫ s in 0..x, (2 + Real.sin s)⁻¹

private theorem staticRate_pos (x : ℝ) : 0 < 2 + Real.sin x := by linarith [Real.neg_one_le_sin x]

private theorem staticDistance_deriv (x : ℝ) : HasDerivAt staticDistance (2 + Real.sin x)⁻¹ x :=
  ((continuous_const.add Real.continuous_sin).inv₀ (fun t => (staticRate_pos t).ne')
    |>.integral_hasStrictDerivAt 0 x).hasDerivAt

private theorem staticDistance_smooth : ContDiff ℝ ∞ staticDistance := by
  apply contDiff_infty_iff_deriv.mpr
  exact ⟨fun x => (staticDistance_deriv x).differentiableAt, by
    rw [show deriv staticDistance = fun x => (2 + Real.sin x)⁻¹ from funext fun x => (staticDistance_deriv x).deriv]
    exact (contDiff_const.add Real.contDiff_sin).inv fun t => (staticRate_pos t).ne'⟩

def staticDistanceIso : ℝ ≃o ℝ := by
  have mono := strictMono_of_deriv_pos (f := staticDistance) fun x =>
    (staticDistance_deriv x).deriv ▸ inv_pos.mpr (staticRate_pos x)
  have lower : Monotone (fun x => staticDistance x - x / 3) := by
    apply monotone_of_deriv_nonneg (fun x => ((staticDistance_deriv x).sub ((hasDerivAt_id x).div_const 3)).differentiableAt)
    intro x
    have d := ((staticDistance_deriv x).sub ((hasDerivAt_id x).div_const 3)).deriv
    change deriv (fun x => staticDistance x - x / 3) x = _ at d
    change 0 ≤ deriv (fun x => staticDistance x - x / 3) x
    rw [d, sub_nonneg, ← one_div (2 + Real.sin x), div_le_div_iff₀ (by norm_num) (staticRate_pos x)]
    linarith [Real.sin_le_one x]
  apply mono.orderIsoOfSurjective _
  apply staticDistance_smooth.continuous.surjective
  · apply tendsto_atTop_mono' atTop _ (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have h := lower hx
    change x / 3 ≤ staticDistance x
    simpa [staticDistance, sub_nonneg] using h
  · apply tendsto_atBot_mono' atBot _ (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 3))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have h := lower hx
    change staticDistance x ≤ x / 3
    simpa [staticDistance, sub_nonpos] using h

def staticChart : Plane ≃ₜ Plane :=
  (Homeomorph.refl ℝ).prodCongr staticDistanceIso.toHomeomorph

private theorem static_inverse_deriv (s : ℝ) :
    HasDerivAt staticDistanceIso.symm (2 + Real.sin (staticDistanceIso.symm s)) s := by
  have inv := (staticDistance_deriv (staticDistanceIso.symm s)).of_local_left_inverse
    (staticDistanceIso.symm.continuous.continuousAt) (inv_ne_zero (staticRate_pos _).ne')
    (Eventually.of_forall fun y => staticDistanceIso.apply_symm_apply y)
  simpa using inv

private theorem staticDistance_lipschitz : LipschitzWith 1 staticDistance := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun z => (staticDistance_deriv z).differentiableAt)
  intro z
  rw [← NNReal.coe_le_coe, coe_nnNorm, (staticDistance_deriv z).deriv, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (staticRate_pos z))]
  change (2 + Real.sin z)⁻¹ ≤ (1 : ℝ)
  rw [inv_le_one₀ (staticRate_pos z)]
  linarith [Real.neg_one_le_sin z]

private theorem static_inverse_lipschitz : LipschitzWith 3 staticDistanceIso.symm := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun z => (static_inverse_deriv z).differentiableAt)
  intro z
  rw [← NNReal.coe_le_coe, coe_nnNorm, (static_inverse_deriv z).deriv, Real.norm_eq_abs,
    abs_of_pos (staticRate_pos _)]
  change 2 + Real.sin _ ≤ 3
  linarith [Real.sin_le_one (staticDistanceIso.symm z)]

private theorem staticDistance_rate (p : Plane) :
    |deriv staticDistance p.2| * lightSpeed inhomogeneousLapse p =
      lightSpeed (deSitter ℝ 0) (p.1, staticDistance p.2) := by
  simp [lightSpeed, deSitter, inhomogeneousLapse, (staticDistance_deriv p.2).deriv,
    abs_of_pos (inv_pos.mpr (staticRate_pos p.2)), (staticRate_pos p.2).ne']

theorem static_optical_causality (p q : Plane) :
    CurvedCausalLe inhomogeneousLapse p q ↔
      CurvedCausalLe (deSitter ℝ 0) (staticChart p) (staticChart q) := by
  constructor
  · exact fun edge => causal_spatial_change staticDistance_lipschitz
      (fun z => (staticDistance_deriv z).differentiableAt) staticDistance_rate edge
  · intro edge
    have e := causal_spatial_change (g := deSitter ℝ 0) (h := inhomogeneousLapse) static_inverse_lipschitz
      (fun z => (static_inverse_deriv z).differentiableAt) (fun z => by
        simp [lightSpeed, deSitter, inhomogeneousLapse, (static_inverse_deriv z.2).deriv,
          abs_of_pos (staticRate_pos _)]) edge
    change CurvedCausalLe inhomogeneousLapse (p.1, staticDistanceIso.symm (staticDistanceIso p.2))
      (q.1, staticDistanceIso.symm (staticDistanceIso q.2)) at e
    simpa using e

private theorem derivative_along {T : Plane → ℝ} (dT : Differentiable ℝ T)
    {p v : Plane} {a : ℝ → Plane} (base : a 0 = p) (velocity : HasDerivAt a v 0) :
    deriv (T ∘ a) 0 = fderiv ℝ T p v := by
  simpa only [← base] using ((dT (a 0)).hasFDerivAt.comp_hasDerivAt 0 velocity).deriv

/-- Pull a smooth temporal function back through a spatial coordinate change
whose differential carries the local light speed into the target light speed. -/
theorem temporal_spatial_pullback {g h : CurvedSplitSpacetime ℝ} (B : ℝ ≃ₜ ℝ)
    (sm : ContDiff ℝ ∞ B) {K : ℝ≥0} (lip : LipschitzWith K B)
    (rate : ∀ p : Plane, |deriv B p.2| * lightSpeed g p = lightSpeed h (p.1, B p.2))
    {T : Plane → ℝ} (hT : IsCauchyTemporal h T) :
    IsCauchyTemporal g (fun p => T (p.1, B p.2)) := by
  let F := (Homeomorph.refl ℝ).prodCongr B
  have edge {p q : Plane} (e : CurvedCausalLe g p q) : CurvedCausalLe h (F p) (F q) :=
    causal_spatial_change lip (sm.differentiable (by simp)) rate e
  have reg : ContDiff ℝ ∞ (fun p : Plane => T (p.1, B p.2)) :=
    hT.smooth.comp (contDiff_fst.prodMk (sm.comp contDiff_snd))
  refine ⟨⟨reg.continuous, fun {_ _} e ne => hT.strict (edge e) (fun eq => ne (F.injective eq)),
    fun γ ray => ?_⟩, reg, ?_⟩
  · have transport {l : Filter ℝ} {p : Plane} (hp : Tendsto (F ∘ γ) l (𝓝 p)) :
        Tendsto γ l (𝓝 (F.symm p)) := by
      simpa [Function.comp_def] using F.symm.continuous.continuousAt.tendsto.comp hp
    apply hT.ends (F ∘ γ)
    exact ⟨⟨F.continuous.comp ray.continuous, ray.time_strict, fun {_ _} lt => edge (ray.reachable lt)⟩,
      fun ⟨p, hp⟩ => ray.noFutureEndpoint ⟨_, transport hp⟩,
      fun ⟨p, hp⟩ => ray.noPastEndpoint ⟨_, transport hp⟩⟩
  · intro p v hv
    let w := deriv B p.2 * v
    have hw : ‖w‖ ≤ lightSpeed h (F p) := by
      change |deriv B p.2 * v| ≤ lightSpeed h (p.1, B p.2)
      rw [abs_mul, ← rate p]
      exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    have du : HasDerivAt (fun r : ℝ => p.1 + r) 1 0 := (hasDerivAt_id 0).const_add _
    have shift (x z : ℝ) : HasDerivAt (fun r : ℝ => x + r • z) z 0 := by
      simpa using ((hasDerivAt_id 0).mul_const z).const_add x
    have db : HasDerivAt (fun r : ℝ => B (p.2 + r • v)) w 0 := by
      exact (sm.differentiable (by simp) p.2).hasDerivAt.comp_of_eq
        (h := fun r : ℝ => p.2 + r • v) 0 (shift p.2 v) (by simp)
    have dT : Differentiable ℝ T := hT.smooth.differentiable (by simp)
    let a := fun r : ℝ => (p.1 + r, B (p.2 + r • v))
    let b := fun r : ℝ => (p.1 + r, B p.2 + r • w)
    have d₁ := derivative_along dT (p := F p) (a := a) (v := (1, w)) (by change a 0 = (p.1, B p.2); simp [a]) (du.prodMk db)
    have d₂ := derivative_along dT (p := F p) (a := b) (v := (1, w)) (by change b 0 = (p.1, B p.2); simp [b])
      (du.prodMk (shift (B p.2) w))
    change 0 < deriv (T ∘ a) 0
    rw [d₁, ← d₂]
    exact hT.temporal (F p) w hw

/-- Order recovery also holds in any smooth spatial chart which transforms
the inhomogeneous speed into an optical time rate. The hypotheses only
concern coordinate derivatives and distances. -/
theorem causal_iff_every_temporal_in_spatial_chart {g h : CurvedSplitSpacetime ℝ} {U : ℝ → ℝ}
    (opt : OpticalTime h U) (B : ℝ ≃ₜ ℝ) (sm : ContDiff ℝ ∞ B)
    {K J : ℝ≥0} (lip : LipschitzWith K B) (invLip : LipschitzWith J B.symm)
    (rate : ∀ z : Plane, |deriv B z.2| * lightSpeed g z = lightSpeed h (z.1, B z.2))
    (p q : Plane) : CurvedCausalLe g p q ↔ ∀ T, IsCauchyTemporal g T → T p ≤ T q := by
  refine ⟨fun edge T hT => ?_, fun clocks => ?_⟩
  · rcases eq_or_ne p q with rfl | ne
    · exact le_rfl
    exact (hT.strict edge ne).le
  · have ne (x : ℝ) : deriv B x ≠ 0 := by
      intro hz
      have r := rate (0, x)
      simp only [hz, abs_zero, zero_mul] at r
      exact (lightSpeed_pos h (0, B x)).ne r
    have invD (x : ℝ) : HasDerivAt B.symm (deriv B (B.symm x))⁻¹ x :=
      ((sm.differentiable (by simp) (B.symm x)).hasDerivAt).of_local_left_inverse
        B.symm.continuous.continuousAt (ne _) (Eventually.of_forall B.apply_symm_apply)
    have invRate (z : Plane) :
        |deriv B.symm z.2| * lightSpeed h z = lightSpeed g (z.1, B.symm z.2) := by
      have r := rate (z.1, B.symm z.2)
      simp only [B.apply_symm_apply, Prod.mk.eta] at r
      rw [(invD _).deriv, abs_inv, ← r, inv_mul_cancel_left₀ (abs_ne_zero.mpr (ne _))]
    have mapped : CurvedCausalLe h (p.1, B p.2) (q.1, B q.2) :=
      (causal_iff_every_cauchy_temporal opt _ _).mpr fun T ht =>
        clocks _ (temporal_spatial_pullback B sm lip rate ht)
    simpa using causal_spatial_change invLip (fun x => (invD x).differentiableAt) invRate mapped

private theorem zero_expansion_optical : OpticalTime (deSitter ℝ 0) id :=
  ⟨contDiff_id, fun p => by simpa [lightSpeed, deSitter] using hasDerivAt_id p.1⟩

theorem inhomogeneous_causal_iff_every_cauchy_temporal (p q : Plane) :
    CurvedCausalLe inhomogeneousLapse p q ↔ ∀ T, IsCauchyTemporal inhomogeneousLapse T → T p ≤ T q :=
  causal_iff_every_temporal_in_spatial_chart zero_expansion_optical staticDistanceIso.toHomeomorph
    staticDistance_smooth staticDistance_lipschitz static_inverse_lipschitz staticDistance_rate p q

private theorem inhomogeneous_spacelike_sites : SpacelikePair inhomogeneousLapse (0, 0) (0, 1) := by
  constructor <;> intro edge
  · have eq := (travel_time edge).resolve_right (lt_irrefl _)
    exact zero_ne_one (congrArg Prod.snd eq)
  · have eq := (travel_time edge).resolve_right (lt_irrefl _)
    exact one_ne_zero (congrArg Prod.snd eq)

theorem inhomogeneous_reversed_clocks :
    ∃ T₁ T₂, IsCauchyTemporal inhomogeneousLapse T₁ ∧ IsCauchyTemporal inhomogeneousLapse T₂ ∧
      T₁ (0, 0) < T₁ (0, 1) ∧ T₂ (0, 1) < T₂ (0, 0) ∧ FoliatedPlan T₁ ≠ FoliatedPlan T₂ :=
  spacelike_reverses_admissibility inhomogeneous_causal_iff_every_cauchy_temporal inhomogeneous_spacelike_sites

open scoped Bundle Manifold in
/-- On the Euclidean real spatial manifold the manifold velocity estimate
gives actual causal reachability for the position-dependent lapse. -/
theorem inhomogeneous_riemannian_curve_reachable {x : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 x (Icc a b))
    (cone : ∀ s ∈ Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) x s 1‖ ≤ lightSpeed inhomogeneousLapse (s, x s)) :
    CurvedCausalLe inhomogeneousLapse (a, x a) (b, x b) :=
  riemannian_curve_reachable 𝓘(ℝ, ℝ) inhomogeneousLapse hab smooth cone

theorem inhomogeneous_globally_hyperbolic : GloballyHyperbolic inhomogeneousLapse := by
  refine ⟨fun _ _ => curvedCausalLe_antisymm, fun p q => ?_⟩
  have eq : causalFuture inhomogeneousLapse p ∩ causalPast inhomogeneousLapse q =
      staticChart ⁻¹' (causalFuture (deSitter ℝ 0) (staticChart p) ∩ causalPast (deSitter ℝ 0) (staticChart q)) :=
    Set.ext fun z => and_congr (static_optical_causality p z) (static_optical_causality z q)
  rw [eq, staticChart.isCompact_preimage]
  exact (optical_globally_hyperbolic zero_expansion_optical).compactDiamonds _ _

/-! ## Verified transfer atlas -/

def wave8CurvedSpacetimeTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W8CURV.SPLIT"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``cauchy_level).toString
      targetConsequenceName := (``cauchy_splitting_shapes_causal_and_foliated_plans).toString
      kind := .shapes
      eliminates := ["Individual influence within a single Cauchy level of a causal or clock-local plan"]
      pricesOrShapes := "Histories cross each level once. Transported clock-local plans read only lower levels."
      leavesOpen := "Other clocks can select different simultaneous events."
      regime := "Orthogonal splits with a Cauchy temporal function." }
  , { bridgeId := "XFER.W8CURV.CLOCKS"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``inhomogeneous_causal_iff_every_cauchy_temporal).toString
      targetConsequenceName := (``inhomogeneous_reversed_clocks).toString
      kind := .prices
      eliminates := ["Foliation-independent authorization of a spacelike individual dependency"]
      pricesOrShapes := "A clock that orders the sites in the required direction must be selected."
      leavesOpen := "Either site can come first under a suitable smooth Cauchy clock."
      regime := "The spatially varying lapse on the real line in its optical distance chart." }
  , { bridgeId := "XFER.W8CURV.GENERATOR"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``deleted_future_outside_development).toString
      targetConsequenceName := (``punctured_horizon_breaks_slice_determination).toString
      kind := .forbids
      eliminates := ["Predicting the deleted event's causal future from the initial slice alone"]
      pricesOrShapes := "Two histories of one strict-past rule agree on the development and disagree on the null generator."
      leavesOpen := "Events outside its future still lie in the domain of dependence above the slice."
      regime := "The expanding plane with the event at time one and position zero removed." }
  , { bridgeId := "XFER.W8CURV.RESPONSE"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``curved_event_horizon_silence).toString
      targetConsequenceName := (``integral_horizon_excludes_response).toString
      kind := .forbids
      eliminates := ["An individual causal reply across the limiting comoving light radius"]
      pricesOrShapes := "Each reception must fit inside the finite conformal travel budget."
      leavesOpen := "A complete-course rule can still read the petition."
      regime := "Positive exponential expansion and decisions at or after the reference time." }
  , { bridgeId := "XFER.W8CURV.TUNING"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``exterior_slice_ball_disjoint).toString
      targetConsequenceName := (``expanding_exterior_ball_toggles_causal_plan).toString
      kind := .leavesOpen
      eliminates := ["Rigid determination of all initial data by one observer's causal past"]
      pricesOrShapes := "A positive exterior distance margin gives a ball of independent data."
      leavesOpen := "Petitions on a separating ball switch the other event's reply while preserving the first past."
      regime := "Strict-past response plans and time-zero petitions in the expanding plane." }
  , { bridgeId := "XFER.W8CURV.COURSE"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``worldline_order).toString
      targetConsequenceName := (``proper_time_course_iff_open_path).toString
      kind := .shapes
      eliminates := ["A mismatch between optimal course responses and compatible open history steps"]
      pricesOrShapes := "The last sampled petition in the strict causal past determines the next reply within the lapse bound."
      leavesOpen := "The schedule and the course of petitions can vary."
      regime := "DDF good agents with in-range valuations along a timelike worldline." } ]

theorem wave8CurvedSpacetimeTransfers_verified :
    wave8CurvedSpacetimeTransfers.length = 6 ∧ (wave8CurvedSpacetimeTransfers.map (·.bridgeId)).Nodup ∧
    ∀ k : TransferKind, k ∈ wave8CurvedSpacetimeTransfers.map (·.kind) := by
  refine ⟨rfl, by decide, fun k => ?_⟩
  cases k <;> decide

structure CurvedProvidenceResults : Prop where
  compactDiamonds : GloballyHyperbolic expandingPlane
  expandingCurvature : ∀ H > 0, ∀ p, riemannXtxt (deSitter ℝ H) p < 0
  staticHyperbolicity : GloballyHyperbolic inhomogeneousLapse
  staticOrder : ∀ p q, CurvedCausalLe inhomogeneousLapse p q ↔
    ∀ T, IsCauchyTemporal inhomogeneousLapse T → T p ≤ T q
  staticCurvature : ∀ t, riemannXtxt inhomogeneousLapse (t, Real.pi / 2) = -3
  slicing : ∀ T, IsCauchyTemporal expandingPlane T →
    ∃ F : (ℝ × ℝ) ≃ₜ ℝ × {p : ℝ × ℝ // T p = 0}, (∀ p, (F p).1 = T p) ∧
      (∀ c, CauchySurface expandingPlane (T ⁻¹' {c})) ∧
      ∀ p q, CurvedCausalLe expandingPlane p q → p ≠ q → T p < T q
  invariantOrder : ∀ p q, CurvedCausalLe expandingPlane p q ↔
    ∀ T, IsCauchyTemporal expandingPlane T → T p ≤ T q
  reversed : SpacelikePair expandingPlane (0, 0) (0, 1) ∧
    westClock (0, 0) < westClock (0, 1) ∧ eastClock (0, 1) < eastClock (0, 0)
  simultaneous : IsCauchyTemporal expandingPlane Prod.fst
  preferredClocks : IsCauchyTemporal expandingPlane westClock ∧ IsCauchyTemporal expandingPlane eastClock ∧
    FoliatedPlan westClock ≠ FoliatedPlan eastClock
  properTime : ∀ (γ : ℝ → ℝ × ℝ), ProperTimeWorldline expandingPlane γ →
    ∀ P, DependsOn (fun s t => StrictEdge expandingPlane (γ s) (γ t)) P ↔ DependsOn (· < ·) P
  course : type_of% (@proper_time_course_iff_open_path.{0, 0})
  lapseRate : type_of% (@properTime_lapse_rate.{0})
  expandingDilation : type_of% (@expanding_properTime_dilation)
  comoving : type_of% comoving_proper_time
  comovingEquality : type_of% comoving_attains_dilation
  splitPlans : type_of% (@cauchy_splitting_shapes_causal_and_foliated_plans.{0})
  completeRules : type_of% (@causal_and_spacelike_rules_complete.{0})
  westIncomplete : FoliatedPlan westClock (petitionRule fun u v => westClock u < westClock v) ∧
    ¬ CompletePlan expandingPlane (petitionRule fun u v => westClock u < westClock v)
  completeWorldline : type_of% (@complete_worldline_counterexample.{0})
  staticReversed : type_of% inhomogeneous_reversed_clocks
  staticLocality : ∀ P : ResponsePlan Plane, (∀ T, IsCauchyTemporal inhomogeneousLapse T → FoliatedPlan T P) →
    ∀ p e, Influences P p e → StrictEdge inhomogeneousLapse p e
  staticSeparation : ∀ T, IsCauchyTemporal inhomogeneousLapse T →
    CompletePlan inhomogeneousLapse ≠ CausalOpenPlan inhomogeneousLapse ∧
    CompletePlan inhomogeneousLapse ≠ FoliatedPlan T ∧ CausalOpenPlan inhomogeneousLapse ≠ FoliatedPlan T
  staticRiemannianTracks : type_of% (@inhomogeneous_riemannian_curve_reachable)
  staticIsometryObstruction : type_of% inhomogeneous_no_flat_isometry
  exteriorLapseObstruction : type_of% (@schwarzschild_exterior_uniform_lapse_obstruction.{0})
  tortoiseForm : type_of% (@schwarzschild_tortoise_radial_form)
  compactCircle : type_of% finite_radius_counterexample
  pseudometricClocks : type_of% pseudometric_clock_order_counterexample
  flatResponse : type_of% flat_response_specialization
  freeInitialData : type_of% freely_prescribe_initial_data
  earlierEmission : type_of% earlier_emission_reaches_observer
  petitionTuning : type_of% expanding_exterior_ball_toggles_causal_plan
  slicePredictionFailure : type_of% punctured_horizon_breaks_slice_determination
  transfers : type_of% wave8CurvedSpacetimeTransfers_verified
  separation : ∀ T, IsCauchyTemporal expandingPlane T →
    CompletePlan expandingPlane ≠ CausalOpenPlan expandingPlane ∧
    CompletePlan expandingPlane ≠ FoliatedPlan T ∧ CausalOpenPlan expandingPlane ≠ FoliatedPlan T
  signalRange : ∀ H > 0, ∀ t t₀ x y : ℝ,
    (∃ s ≥ t₀, CurvedCausalLe (deSitter ℝ H) (t, x) (s, y)) ↔
      dist x y < (∫ u in Ioi t, 1 / (deSitter ℝ H).scale u)
  causalSilence : ∀ H > 0, ∀ t₀ x y : ℝ, (∫ u in Ioi t₀, 1 / (deSitter ℝ H).scale u) ≤ dist x y →
    ∀ P, CausalOpenPlan (deSitter ℝ H) P → ∀ s ≥ t₀, ∀ t, ¬ Influences P (s, y) (t, x)
  tuning : ∀ p : ℝ × ℝ, ∃ y : ℝ, ∃ r > 0, (Metric.ball y r).Nonempty ∧
    Disjoint (Metric.ball y r) {z | CurvedCausalLe expandingPlane (0, z) p} ∧
    ∀ {A B : Type} (F : (ℝ → A) → ℝ × ℝ → B), InitialEvolution expandingPlane F →
      ∀ f h, Set.EqOn f h (Metric.ball y r)ᶜ → ∀ q ∈ causalPast expandingPlane p, F f q = F h q
  puncture : futureCauchyDev initialSlice ⊂ {p : Punctured | 0 ≤ p.val.1}
  disjoint : Disjoint initialSlice (futureCauchyHorizon initialSlice)
  generatorIsNull : ∀ s, intervalForm expandingPlane (horizonGenerator s).val
    (deriv (fun u => (horizonGenerator u).val) s) = 0
  generator : PastRay (horizonGenerator 0) horizonGenerator ∧
    range horizonGenerator ⊆ futureCauchyHorizon initialSlice ∧
    Tendsto (fun s => (horizonGenerator s).val) atBot (𝓝 singularEvent)

theorem wave8_curved_spacetime_bernal_sanchez_providence_master : CurvedProvidenceResults where
  compactDiamonds := optical_globally_hyperbolic optical_plane
  expandingCurvature H hH p := by rw [expanding_riemann]; exact neg_lt_zero.mpr (sq_pos_of_pos hH)
  staticHyperbolicity := inhomogeneous_globally_hyperbolic
  staticOrder := inhomogeneous_causal_iff_every_cauchy_temporal
  staticCurvature := inhomogeneous_riemann
  slicing _ h := bernal_sanchez_split_cauchy_duality h.toCauchyTime
  invariantOrder := causal_iff_every_cauchy_temporal optical_plane
  reversed := ⟨curved_andromeda.1, curved_andromeda.2.1, curved_andromeda.2.2.1⟩
  simultaneous := coordinate_temporal _
  preferredClocks := ⟨west_temporal, east_temporal, changing_foliation_changes_plans⟩
  properTime _ h := worldline_sequential_iff h.toIsFutureCausalCurve
  course := @proper_time_course_iff_open_path
  lapseRate := @properTime_lapse_rate
  expandingDilation := @expanding_properTime_dilation
  comoving := comoving_proper_time
  comovingEquality := comoving_attains_dilation
  splitPlans := @cauchy_splitting_shapes_causal_and_foliated_plans
  completeRules := @causal_and_spacelike_rules_complete
  westIncomplete := ⟨petitionRule_local _, west_foliated_plan_not_complete⟩
  completeWorldline := @complete_worldline_counterexample
  staticReversed := inhomogeneous_reversed_clocks
  staticLocality _ rule _ _ := all_temporal_foliated_influences_causal inhomogeneous_causal_iff_every_cauchy_temporal rule
  staticSeparation _ h := curved_plan_classes_distinct h.toCauchyTime inhomogeneous_spacelike_sites
  staticRiemannianTracks := @inhomogeneous_riemannian_curve_reachable
  staticIsometryObstruction := inhomogeneous_no_flat_isometry
  exteriorLapseObstruction := @schwarzschild_exterior_uniform_lapse_obstruction
  tortoiseForm := @schwarzschild_tortoise_radial_form
  compactCircle := finite_radius_counterexample
  pseudometricClocks := pseudometric_clock_order_counterexample
  flatResponse := flat_response_specialization
  freeInitialData := freely_prescribe_initial_data
  earlierEmission := earlier_emission_reaches_observer
  petitionTuning := expanding_exterior_ball_toggles_causal_plan
  slicePredictionFailure := punctured_horizon_breaks_slice_determination
  transfers := wave8CurvedSpacetimeTransfers_verified
  separation _ h := curved_plan_classes_distinct h.toCauchyTime curved_andromeda.1
  signalRange _ hH t t₀ x y := by rw [deSitter_horizon_integral hH]; exact observer_past_iff hH t t₀ x y
  causalSilence _ hH _ _ _ far _ rule := integral_horizon_excludes_response hH rule far
  tuning := expanding_open_slice_tuning
  puncture := punctured_development_proper
  disjoint := slice_disjoint_horizon
  generatorIsNull := horizonGenerator_null
  generator := past_inextendible_horizon_generator

end

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Curved-Spacetime Bernal-Sanchez Providence"
  master := some ``wave8_curved_spacetime_bernal_sanchez_providence_master
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave8CurvedSpacetimeTransfers
  reachabilityMode := .transitiveDdfThmPruned
  bridgeIdPrefix := "XFER.W8CURV."
  -- Five standalone curved-spacetime targets (`SPLIT`, `CLOCKS`, `GENERATOR`, `RESPONSE`, `TUNING`) invoke zero imported DDF theorems.
  requireImportedSources := false
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end DDF.UnifiedReality.QuantumAndRelativity.CurvedSpacetimeBernalSanchezProvidence

