import DDF.Epistemology
import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Foundations.InformationAndCoding
import DDF.Reality.WorldviewComparisonEngine
import DDF.FrontierDiscovery.QuantumBornRuleMeasuredWorkTUR
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.UniformOn
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Physics, Cosmology, and Causal Order

- **Purpose:** Conditional physical models of quantum measurement/no-signalling, Landauer ensemble-mean heat vs. single-trial fluctuations, Landau double-well landscapes, triple-alpha sensitivity, and cosmological expansion bounds.
- **Claims and Loci Covered:** Chapters 6 and 7 (`c06-quantum`, `c06-information`, `c07-forms-that-retain-a-past`); Appendix B Claims `16`, `17`, `17A`, `19`, `20`.
- **Formal Boundaries:** Physical constants and empirical measurements enter as external inputs; the theorems prove conditional consequences of stated laws and expose countermodels where unstated premises fail.
- **Connected Hinges and Frontier Modules:** `DDF.FrontierDiscovery.QuantumBornRuleMeasuredWorkTUR` (`quantum_forward_work_tur`); bridged with `DDF.UnifiedReality.DomainSynthesisBridges.QuantumAndPhysicsBridge` (`GroundedContextLimits`, `averaged_comoving_past_boundary`) in `DDF.Bridge.CorpusToReality`.
-/

namespace DDF.PhysicsAndCosmology

open MeasureTheory Set
open scoped ENNReal
open DDF.Foundations DDF.Reality

section ParameterMeasures

/-- Claim 19. Countable additivity exhausts the mass by integer singletons.
Equal positive masses have infinite sum, so a finite equal-mass measure vanishes. -/
theorem finite_equal_atoms_on_int (μ : Measure ℤ) [IsFiniteMeasure μ]
    (c : ℝ≥0∞) (equalAtoms : ∀ n : ℤ, μ {n} = c) : c = 0 ∧ μ = 0 :=
  ProbabilityAndBayesianInference.finite_eq_zero_of_constant_singletons μ equalAtoms

/-- Translation invariance in the Mathlib sense makes every atom a translate of zero. -/
theorem no_translation_invariant_probability_on_int (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    ¬ μ.IsAddLeftInvariant :=
  ProbabilityAndBayesianInference.not_isAddLeftInvariant μ

/-- On the same two possible parameter settings with the same viability test,
every target probability is attainable by a normalized countably additive prior. -/
theorem any_viability_probability (p : unitInterval) :
    ∃ μ : Measure ℤ, IsProbabilityMeasure μ ∧ μ.real {0} = (p : ℝ) ∧ μ ({0, 1}ᶜ) = 0 := by
  let setting (b : Bool) : ℤ := if b then 0 else 1
  obtain ⟨μ, hμ, mass⟩ := ProbabilityAndBayesianInference.exists_probability_apply_eq
    (measurableSet_singleton true) (mem_singleton true) (by decide : false ∉ ({true} : Set Bool))
    (ENNReal.ofReal_le_one.mpr p.2.2)
  have meas : Measurable setting := measurable_of_countable _
  refine ⟨μ.map setting, (Measure.isProbabilityMeasure_map_iff meas.aemeasurable).2 hμ, ?_, ?_⟩
  · have fiber : setting ⁻¹' {0} = {true} := by ext b; cases b <;> simp [setting]
    change ((μ.map setting) {0}).toReal = _
    rw [Measure.map_apply meas (measurableSet_singleton _), fiber, mass, ENNReal.toReal_ofReal p.2.1]
  · have outside : setting ⁻¹' ({0, 1}ᶜ) = ∅ := by ext b; cases b <;> simp [setting]
    rw [Measure.map_apply meas MeasurableSet.of_discrete, outside, measure_empty]

/-- A density is one presentation of a probability law. Its normalization gives
a probability measure, and the target's mass is bounded by one. -/
theorem density_target {Θ : Type*} [MeasurableSpace Θ] (base : Measure Θ)
    (density : Θ → ℝ≥0∞) (normalized : ∫⁻ x, density x ∂base = 1)
    (V : Set Θ) (target : MeasurableSet V) :
    IsProbabilityMeasure (base.withDensity density) ∧ (∫⁻ x in V, density x ∂base) ≤ 1 :=
  ProbabilityAndBayesianInference.density_target base density normalized V target

/-- The singleton supporting this probability measure is Lebesgue-null.
Every density against Lebesgue measure gives that singleton zero mass. -/
theorem point_prior_has_no_lebesgue_density (x : ℝ) :
    ¬ ∃ f : ℝ → ℝ≥0∞, volume.withDensity f = Measure.dirac x := by
  rintro ⟨f, law⟩
  have null := withDensity_absolutelyContinuous volume f (measure_singleton x)
  rw [law, Measure.dirac_apply_of_mem (mem_singleton x)] at null
  exact one_ne_zero null

/-- Re-expressing an existing prior and target in new measurable coordinates
preserves the answer, including for a singular prior. -/
theorem reparameterized_likelihood {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (prior : Measure Θ) (coordinates : Θ ≃ᵐ Ξ) (V : Set Θ) (target : MeasurableSet V) :
    prior.map coordinates (coordinates '' V) = prior V :=
  ProbabilityAndBayesianInference.reparameterized_likelihood prior coordinates V target

/-- Weighting possible observers yields a new probability only after
normalization by finite positive total weight. -/
theorem normalized_selection {Θ : Type*} [MeasurableSpace Θ] (prior : Measure Θ)
    (weight : Θ → ℝ≥0∞) (nonzero : (∫⁻ x, weight x ∂prior) ≠ 0)
    (finite : (∫⁻ x, weight x ∂prior) ≠ ⊤) (V : Set Θ) (target : MeasurableSet V) :
    let Z := ∫⁻ x, weight x ∂prior
    let selected := Z⁻¹ • prior.withDensity weight
    IsProbabilityMeasure selected ∧ selected V = (∫⁻ x in V, weight x ∂prior) / Z :=
  ProbabilityAndBayesianInference.normalized_selection prior weight nonzero finite V target

end ParameterMeasures

/-- For two exhaustive rival hypotheses with interior prior odds, Bayes updating
raises the first hypothesis's probability exactly when its target likelihood
exceeds the rival's. A tolerance calculation supplies neither likelihood by itself. -/
theorem viability_evidence_favors_iff (prior design rival : unitInterval)
    (possible : 0 < (prior : ℝ)) (alternative : (prior : ℝ) < 1)
    (observed : 0 < (prior : ℝ) * design + (1 - prior : ℝ) * rival) :
    ((prior : ℝ) < prior * (design : ℝ) / (prior * design + (1 - prior) * rival)) ↔
      (rival : ℝ) < design :=
  ProbabilityAndBayesianInference.viability_evidence_favors_iff prior design rival
    possible alternative observed

open WorldviewComparisonEngine in
/-- For a register containing one viability observation, both forecasts can be realized
on the same two settings. The engine updates by the ratio of the two target masses. -/
theorem registered_viability_odds {Domain Source Outcome Commitment Test : Type*}
    [DecidableEq Source] {R : EvidenceRegister Domain Source Outcome}
    (A B : WorldviewAccount Commitment Test R) (e : Source) (single : R.sources = {e}) :
    ∃ μ ν : Measure ℤ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ({0, 1}ᶜ) = 0 ∧ ν ({0, 1}ᶜ) = 0 ∧
      μ.real {0} = (A.likelihood e).val ∧ ν.real {0} = (B.likelihood e).val ∧
      posteriorOdds A B = (A.priorWeight / B.priorWeight) * (μ.real {0} / ν.real {0}) := by
  obtain ⟨μ, hμ, a, sa⟩ := any_viability_probability
    ⟨_, (A.likelihood e).property.1.le, (A.likelihood e).property.2⟩
  obtain ⟨ν, hν, b, sb⟩ := any_viability_probability
    ⟨_, (B.likelihood e).property.1.le, (B.likelihood e).property.2⟩
  refine ⟨μ, ν, hμ, hν, sa, sb, a, b, ?_⟩
  rw [posteriorOdds_factorization, bayesFactor, single, Finset.prod_singleton, a, b]
  rfl

section Models

/-- Exact closure at one sampling interval. The observation chooses the fibers. -/
def Descends {Micro Macro : Type*} (observe : Micro → Macro)
    (step : Micro → Micro) (law : Macro → Macro) : Prop :=
  ∀ s, observe (step s) = law (observe s)

/-- An autonomous macro law exists exactly when equal observations predict equal
next observations. Surjectivity ensures that all reported macrostates are realized. -/
theorem exists_law_iff_preserves_fibers {Micro Macro : Type*}
    (observe : Micro → Macro) (onto : Function.Surjective observe) (step : Micro → Micro) :
    (∃ law, Descends observe step law) ↔
      ∀ s t, observe s = observe t → observe (step s) = observe (step t) := by
  constructor
  · rintro ⟨law, h⟩ s t same
    rw [h s, h t, same]
  · intro preserves
    exact ⟨fun m => observe (step ((onto m).choose)), fun s =>
      preserves _ _ (onto (observe s)).choose_spec.symm⟩

/-- Two interacting bits, sampled after one update. -/
def coupledStep (s : Bool × Bool) : Bool × Bool := (s.2, !s.1)

/-- A collective variable sensitive to either constituent. -/
def parity (s : Bool × Bool) : Bool := xor s.1 s.2

/-- Claim 17A. Parity loses micro information yet has an exact derived law.
The first bit alone has no autonomous law at the same sampling interval. -/
theorem coarse_laws_depend_on_observation :
    Function.Surjective parity ∧ ¬ Function.Injective parity ∧
    Descends parity coupledStep Bool.not ∧
    ¬ ∃ law, Descends Prod.fst coupledStep law := by
  refine ⟨fun b => ⟨(false, b), by cases b <;> rfl⟩, ?_, ?_, ?_⟩
  · intro inj
    have := inj (a₁ := (false, false)) (a₂ := (true, true)) rfl
    contradiction
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> rfl
  · rintro ⟨law, h⟩
    have e := (h (false, false)).trans (h (false, true)).symm
    contradiction

/-- Changing only the sampling interval restores closure for the first bit. -/
theorem two_steps_close_first_bit :
    Descends Prod.fst (coupledStep ∘ coupledStep) Bool.not := fun _ => rfl

/-- The intervention experiment at the two resolutions in Chapter 7 line 114.
A singleton fiber and a two-element fiber receive different weights when one
samples the three microstates uniformly or the two macrostates uniformly. -/
theorem uniform_interventions_depend_on_resolution :
    let observe := fun i : Fin 3 => decide (i = 0)
    let micro := ProbabilityTheory.uniformOn (univ : Set (Fin 3))
    let macroLaw := ProbabilityTheory.uniformOn (univ : Set Bool)
    (micro.map observe) {true} = 1/3 ∧ macroLaw {true} = 1/2 ∧ micro.map observe ≠ macroLaw := by
  dsimp only
  have fiber : (fun i : Fin 3 => decide (i = 0)) ⁻¹' {true} = {0} := by ext i; simp
  have projected :
      ((ProbabilityTheory.uniformOn univ).map (fun i : Fin 3 => decide (i = 0))) {true} =
        1/3 := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), fiber,
      ProbabilityTheory.uniformOn_univ]
    simp
  have direct : ProbabilityTheory.uniformOn (univ : Set Bool) {true} = 1/2 := by
    rw [ProbabilityTheory.uniformOn_univ]
    simp
  refine ⟨projected, direct, ?_⟩
  intro same
  rw [same, direct] at projected
  norm_num at projected

/-- A necessary test for attributing a fundamentally underivable law: an exact
derivation from the stipulated complete microdynamics would defeat that attribution.
The concrete many-to-one parity law defeats it, even though one-bit prediction fails. -/
theorem effective_law_without_strong_novelty (novel : (Bool → Bool) → Prop)
    (underivable : ∀ law, novel law → ¬ Descends parity coupledStep law) :
    ¬ novel Bool.not ∧ ¬ Function.Injective parity :=
  ⟨fun h => underivable _ h coarse_laws_depend_on_observation.2.2.1,
    coarse_laws_depend_on_observation.2.1⟩

/-- Claim 17. Whether a transition achieves a goal requires a specified standard.
These distinct standards evaluate the very same physical history. -/
theorem same_history_opposite_goal_verdicts :
    ∃ (start : Bool × Bool) (goal₁ goal₂ : Set Bool),
      parity (coupledStep start) ∈ goal₁ ∧ parity (coupledStep start) ∉ goal₂ ∧
      parity start ∉ goal₁ ∧ parity start ∈ goal₂ :=
  ⟨(false, false), {true}, {false}, rfl, by decide, by decide, rfl⟩

/-- A conserved resource can support either of two recipients. Total resource
alone cannot decide the first recipient's viability, even at a fixed threshold. -/
theorem total_resources_underdetermine_viability (threshold : ℕ) (needed : 0 < threshold) :
    ¬ ∃ judge : ℕ → Prop, ∀ left right : ℕ, judge (left + right) ↔ threshold ≤ left := by
  rintro ⟨judge, works⟩
  have enough : judge threshold := by simpa using (works threshold 0).2 (le_refl _)
  have lacks := (works 0 threshold).1 (by simpa using enough)
  exact (Nat.not_le_of_gt needed) lacks

/-- Theological interpretation of events. Sustaining created action is universal
within this account. A sign involves personal action and a marked revelatory role. -/
structure Providence (Event : Type*) where
  sustained : Event → Prop
  sustainsAll : ∀ e, sustained e
  personalAct : Event → Prop
  signRole : Event → Prop

def Providence.miraculousSign {Event : Type*} (p : Providence Event) (e : Event) : Prop :=
  p.personalAct e ∧ p.signRole e

/-- Claim 2C. Fix the entire lawful microhistory and its collective effect.
Two interpretations both sustain it and allow personal action. They disagree
on marked sign status. A marked sign in this example uses ordinary means. -/
theorem created_means_underdetermine_sign (s : Bool × Bool) :
    ∃ ordinary marked : Providence (Bool × Bool),
      ordinary.sustained s ∧ marked.sustained s ∧
      ordinary.personalAct = marked.personalAct ∧ ordinary.personalAct s ∧
      parity (coupledStep s) ≠ parity s ∧
      ¬ ordinary.miraculousSign s ∧ marked.miraculousSign s := by
  refine ⟨⟨fun _ => True, fun _ => trivial, fun _ => True, fun _ => False⟩,
    ⟨fun _ => True, fun _ => trivial, fun _ => True, fun e => e = s⟩,
    trivial, trivial, rfl, trivial, ?_, fun h => h.2, trivial, rfl⟩
  rw [coarse_laws_depend_on_observation.2.2.1 s]
  cases parity s <;> decide

/-- Flipping both bits changes the microstate while preserving parity. Both
interpretations allow the same personal act at that exceptional outcome. -/
theorem exceptional_event_without_collective_change (s : Bool × Bool) :
    ∃ (outcome : Bool × Bool) (marked unmarked : Providence (Bool × Bool)),
      outcome ≠ s ∧ outcome ≠ coupledStep s ∧ parity outcome = parity s ∧
      marked.personalAct = unmarked.personalAct ∧
      marked.miraculousSign outcome ∧ ¬ unmarked.miraculousSign outcome := by
  let outcome := (!s.1, !s.2)
  refine ⟨outcome, ⟨fun _ => True, fun _ => trivial, fun e => e = outcome, fun e => e = outcome⟩,
    ⟨fun _ => True, fun _ => trivial, fun e => e = outcome, fun _ => False⟩,
    ?_, ?_, ?_, rfl, ⟨rfl, rfl⟩, fun h => h.2⟩
  all_goals rcases s with ⟨a, b⟩; cases a <;> cases b <;> decide

/-- Claim 16. Calibrated error bounds make sufficiently discrepant predictions
jointly impossible. The observation alone does not select the faulty assumption. -/
theorem discrepant_prediction {actual reading prediction calibration tolerance : ℝ}
    (calibrated : |reading - actual| ≤ calibration)
    (discrepancy : calibration + tolerance < |reading - prediction|) :
    ¬ |actual - prediction| ≤ tolerance := by
  intro fits
  have triangle := abs_add_le (reading - actual) (actual - prediction)
  rw [sub_add_sub_cancel] at triangle
  linarith

/-- A finite observer population. Among 100 equally weighted observers, ten
have genuine records and nine of those see these data. Ninety have fabricated
records and just one of those sees these data. Conditioning reverses the majority. -/
theorem conditioning_on_the_record_can_reverse_the_majority :
    let genuine := Finset.univ.filter (fun i : Fin 100 => i.val < 10)
    let matching := Finset.univ.filter (fun i : Fin 100 => i.val < 9 ∨ i.val = 10)
    genuine.card < (Finset.univ \ genuine).card ∧
      (matching \ genuine).card < (matching ∩ genuine).card := by decide

end Models

section Mechanics

/-- The physical branch is the unique nonnegative ground crossing, including h = 0. -/
theorem impact_time {h g t : ℝ} (height : 0 ≤ h) (gravity : 0 < g) (future : 0 ≤ t) :
    h - g * t ^ 2 / 2 = 0 ↔ t = Real.sqrt (2 * h / g) := by
  have root := Real.sq_sqrt (div_nonneg (by positivity : 0 ≤ 2 * h) gravity.le)
  constructor
  · intro ground
    have sq : t ^ 2 = 2 * h / g := (eq_div_iff gravity.ne').mpr (by linarith)
    rw [← sq, Real.sqrt_sq future]
  · rintro rfl
    rw [root]
    field_simp
    ring

theorem projectile_example :
    let t := Real.sqrt (2 * 1.25 / 9.81)
    0.5045 < t ∧ t < 0.5055 ∧ 1.005 < 2 * t ∧ 2 * t < 1.015 := by
  dsimp
  have lo : (0.5045 : ℝ) < Real.sqrt (2 * 1.25 / 9.81) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hi : Real.sqrt (2 * 1.25 / 9.81) < 0.5055 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨lo, hi, by linarith, by linarith⟩

theorem flight_energy (m g h v t : ℝ) :
    m / 2 * (v ^ 2 + (-g * t) ^ 2) + m * g * (h - g * t ^ 2 / 2) =
      m / 2 * v ^ 2 + m * g * h := by ring

/-- First variation of the action for the ballistic path. The derivative of
the boundary term is the first-order integrand, and fixed endpoints kill it. -/
theorem ballistic_first_variation (m v g a b : ℝ) (ξ η dξ dη : ℝ → ℝ)
    (dx : ∀ t ∈ uIcc a b, HasDerivAt ξ (dξ t) t)
    (dy : ∀ t ∈ uIcc a b, HasDerivAt η (dη t) t)
    (endpoints : ξ a = 0 ∧ ξ b = 0 ∧ η a = 0 ∧ η b = 0)
    (integrable : IntervalIntegrable (fun t => m*v*dξ t - m*g*(t*dη t + η t)) volume a b) :
    (∫ t in a..b, m*v*dξ t - m*g*(t*dη t + η t)) = 0 := by
  have d (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt
      (fun x => m*v*ξ x - m*g*(x*η x)) (m*v*dξ t - m*g*(t*dη t + η t)) t := by
    convert ((dx t ht).const_mul (m*v)).sub
      (((hasDerivAt_id t).mul (dy t ht)).const_mul (m*g)) using 1
    · rfl
    · simp [add_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d integrable]
  simp [endpoints.1, endpoints.2.1, endpoints.2.2.1, endpoints.2.2.2]

/-- With c in metres per second the Lorentz offset is in seconds.
The ratio v/c is 3/5 and the events have positive spatial separation. -/
theorem moving_clock_example :
    let factor := Real.sqrt (1 - (3/5 : ℝ)^2)
    let offset := (1 / factor) * (0 - (3/5) * 300 / 299792458) * 10^6
    10 * factor = 8 ∧ -0.755 < offset ∧ offset < -0.745 := by
  have h : Real.sqrt (1 - (3/5 : ℝ)^2) = 4/5 := by
    rw [show 1 - (3/5 : ℝ)^2 = (4/5 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp
  rw [h]
  norm_num

theorem weak_field_clock_example :
    3.55 < (9.81 * 0.33 / 299792458^2 : ℝ) * 10^17 ∧
      (9.81 * 0.33 / 299792458^2 : ℝ) * 10^17 < 3.65 := by norm_num

/-- In units with c = 1, a future-directed nonzero causal interval keeps its
time orientation under a subluminal boost. The spatial orientation is arbitrary. -/
theorem boost_preserves_causal_order {β dx dt : ℝ} (subluminal : |β| < 1)
    (future : 0 < dt) (causal : |dx| ≤ dt) :
    0 < (dt - β*dx) / Real.sqrt (1 - β^2) := by
  have bound : β*dx ≤ |β| * dt := calc
    _ ≤ |β*dx| := le_abs_self _
    _ = _ := abs_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left causal (abs_nonneg _)
  have strict := mul_lt_mul_of_pos_right subluminal future
  have speed := abs_lt.mp subluminal
  have product := mul_pos (sub_pos.mpr speed.2) (show 0 < 1 + β by linarith [speed.1])
  exact div_pos (by linarith) (Real.sqrt_pos.2 (by linarith only [product]))

end Mechanics

section QuantumAndThermal

theorem coherent_interference (a b : ℂ) :
    Complex.normSq (a+b) = Complex.normSq a + Complex.normSq b + 2 * (star a * b).re := by
  rw [add_comm a b, Complex.normSq_add]
  change _ + _ + 2 * (b * star a).re = _
  rw [mul_comm b (star a)]
  ring

/-- Equal squared path magnitudes permit different outcome probabilities. -/
theorem interference_phase_witness :
    ∃ a b : ℂ, Complex.normSq b = Complex.normSq (-b) ∧
      Complex.normSq (a + b) = 1 / 4 ∧ Complex.normSq (a + -b) = 0 := by
  refine ⟨(1 / 4 : ℝ), (1 / 4 : ℝ), ?_⟩
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im]

/-- The singlet has two nonzero off-diagonal amplitudes and zero diagonal.
Every pure product has determinant zero, which excludes that pattern. -/
theorem singlet_has_no_product_amplitudes {q : ℂ} (amplitude : q ≠ 0) :
    ¬ ∃ a b c d : ℂ, a*c = 0 ∧ a*d = q ∧ b*c = -q ∧ b*d = 0 := by
  rintro ⟨a,b,c,d,zero₁,up,down,zero₂⟩
  have det : (a*d)*(b*c) = (a*c)*(b*d) := by ring
  rw [up, down, zero₁, zero₂, zero_mul] at det
  exact (mul_ne_zero amplitude (neg_ne_zero.mpr amplitude)) det

def sign (b : Bool) : ℝ := if b then 1 else -1

def chsh (a₀ a₁ b₀ b₁ : Bool) : ℝ :=
  sign a₀ * (sign b₀ + sign b₁) + sign a₁ * (sign b₀ - sign b₁)

theorem chsh_local (a₀ a₁ b₀ b₁ : Bool) : |chsh a₀ a₁ b₀ b₁| = 2 := by
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> norm_num [chsh, sign]

/-- A shared normalized ensemble of local instructions, used for all four settings. -/
theorem chsh_mixture {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (nonnegative : ∀ i ∈ s, 0 ≤ w i) (normalized : ∑ i ∈ s, w i = 1)
    (a₀ a₁ b₀ b₁ : ι → Bool) :
    |∑ i ∈ s, w i * chsh (a₀ i) (a₁ i) (b₀ i) (b₁ i)| ≤ 2 := by
  calc
    _ ≤ ∑ i ∈ s, |w i * chsh (a₀ i) (a₁ i) (b₀ i) (b₁ i)| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ i ∈ s, w i * 2 := Finset.sum_congr rfl fun i hi => by
      rw [abs_mul, abs_of_nonneg (nonnegative i hi), chsh_local]
    _ = 2 := by rw [← Finset.sum_mul, normalized, one_mul]

/-- If the selected hidden instruction can depend on the tested setting pair,
local response functions can produce the algebraic CHSH value four. -/
theorem setting_selection_countermodel :
    ∃ (select : Bool → Bool → Bool) (a b : Bool → Bool → ℝ),
      (∀ setting hidden, |a setting hidden| = 1 ∧ |b setting hidden| = 1) ∧
      (let E := fun x y => a x (select x y) * b y (select x y)
       E false false + E false true + E true false - E true true = 4) := by
  refine ⟨fun x y => x && y, fun _ _ => 1, fun _ hidden => sign (!hidden), ?_, ?_⟩
  · intro _ hidden
    cases hidden <;> norm_num [sign]
  · norm_num [sign]

/-- A deterministic signalling box can violate CHSH. Quantum no-signalling
therefore needs a separate marginal-statistics argument. -/
theorem chsh_violation_alone_allows_signalling :
    ∃ outcomes : Bool → Bool → Bool × Bool,
      (let E := fun a b => sign (outcomes a b).1 * sign (outcomes a b).2
       2 < E false false + E false true + E true false - E true true) ∧
      (outcomes false true).2 ≠ (outcomes true true).2 := by
  refine ⟨fun a b => (false, a && b), ?_, by decide⟩
  norm_num [sign]

/-- Multiplying the six context products counts every sign twice. Five positive
products and one negative product cannot come from a common value assignment. -/
theorem contextual_parity_obstruction (a b c d e f g h i : ℝ)
    (unitSquares : ∀ x ∈ [a,b,c,d,e,f,g,h,i], x ^ 2 = 1) :
    (a*b*c)*(d*e*f)*(g*h*i)*(a*d*g)*(b*e*h)*(c*f*i) ≠ -1 := by
  have product : (a*b*c)*(d*e*f)*(g*h*i)*(a*d*g)*(b*e*h)*(c*f*i) =
      a^2*b^2*c^2*d^2*e^2*f^2*g^2*h^2*i^2 := by ring
  rw [product]
  norm_num [unitSquares _ (by simp : a ∈ [a,b,c,d,e,f,g,h,i]),
    unitSquares b (by simp), unitSquares c (by simp), unitSquares d (by simp),
    unitSquares e (by simp), unitSquares f (by simp), unitSquares g (by simp),
    unitSquares h (by simp), unitSquares i (by simp)]

/-- The six signed terms in the contextuality score have negative product
for any noncontextual assignment. At least one term lowers the sum by two. -/
theorem contextual_score_bound :
    ∀ a b c d e f : Bool,
    let val := fun x : Bool => if x then (1 : ℤ) else -1
    val a * val b * val c * val d * val e * val f = -1 →
      val a + val b + val c + val d + val e + val f ≤ 4 := by decide

/-- State-count ratio for the free ideal gas, relative to a positive reference count. -/
theorem expansion_entropy (k Ω : ℝ) (N : ℕ) (states : 0 < Ω) :
    k * Real.log (Ω * 2^N) - k * Real.log Ω = N * k * Real.log 2 := by
  rw [Real.log_mul states.ne' (by positivity), Real.log_pow]
  ring

/-- At unit transmissivity C is the first port. The thermal comparison
is then an equality even with an arbitrary second input. When that input has
positive entropy, joint output entropy differs from the entropy of C. -/
theorem beam_splitter_endpoint {S_A S_B S_C S_CD : ℝ} (scale : ℝ → ℝ)
    (firstPort : S_C = S_A) (jointEntropy : S_CD = S_A + S_B)
    (secondMixed : 0 < S_B) :
    scale S_C = 1 * scale S_A + (1-1) * scale S_B ∧ S_C < S_CD := by
  exact ⟨by simp [firstPort], by linarith⟩

open InformationAndCoding in
/-- At unit transmission, independent inputs diagonal in finite mode bases give the
product table on the two output ports. Marginalizing over D recovers the complete
law on C. The joint entropy exceeds the retained entropy exactly by D's entropy. -/
theorem beam_splitter_endpoint_diagonal {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} {q : β → ℝ} (hp : IsProbabilityOn Finset.univ p)
    (hq : IsProbabilityOn Finset.univ q) :
    let outputs := fun z : α × β => p z.1 * q z.2
    firstMarginal outputs = p ∧
      entropy Finset.univ outputs - entropy Finset.univ (firstMarginal outputs) =
        entropy Finset.univ q := by
  dsimp only
  have first : firstMarginal (fun z : α × β => p z.1 * q z.2) = p := by
    funext x
    simp only [firstMarginal, ← Finset.mul_sum, hq.2, mul_one]
  refine ⟨first, ?_⟩
  rw [first]
  simp only [entropy, Fintype.sum_prod_type, entropyTerm_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hp.2, hq.2, one_mul]
  ring

/-- Conditional conversion of the entropy balance into a bound on ensemble mean heat. -/
theorem landauer_bound {Q k T : ℝ} (bath : 0 < T)
    (entropyBalance : 0 ≤ -k * Real.log 2 + Q/T) : k*T*Real.log 2 ≤ Q := by
  have := (le_div_iff₀ bath).mp (show k * Real.log 2 ≤ Q/T by linarith)
  linarith

open InformationAndCoding in
/-- A deterministic reset takes both input bits to one state. In a two-path
isothermal model, local detailed balance relates each path's bath heat to its
reverse probability. Gibbs' inequality gives the fair-input mean heat bound,
with equality precisely for equiprobable reverse paths. -/
theorem landauer_fair_reset {k T : ℝ} (boltzmann : 0 < k) (bath : 0 < T)
    (reverse heat : Bool → ℝ) (law : IsProbabilityOn Finset.univ reverse)
    (possible : ∀ b, 0 < reverse b)
    (balance : ∀ b, heat b = -(k * T) * Real.log (reverse b)) :
    let mean := ∑ b, fairBit b * heat b
    k*T*Real.log 2 ≤ mean ∧ (mean = k*T*Real.log 2 ↔ reverse = fairBit) := by
  have support : SupportIncluded Finset.univ fairBit reverse := fun b _ _ => possible b
  have pos : 0 < k*T*Real.log 2 := mul_pos (mul_pos boltzmann bath) (Real.log_pos (by norm_num))
  have term (b : Bool) : fairBit b * heat b =
      -(k*T*Real.log 2) * (fairBit b * Real.logb 2 (reverse b)) := by
    rw [balance, Real.logb]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have mean : (∑ b, fairBit b * heat b) =
      (k*T*Real.log 2) * (1 + klDivergence Finset.univ fairBit reverse) := by
    simp_rw [term]
    rw [← Finset.mul_sum, klDivergence_eq_crossEntropy_sub_entropy fairBit_isProbabilityOn support,
      entropy_fairBit]
    ring
  dsimp only
  rw [mean]
  have nonneg := klDivergence_nonneg fairBit_isProbabilityOn law support
  constructor
  · linarith only [mul_nonneg pos.le nonneg]
  · rw [show (k*T*Real.log 2) * (1 + klDivergence Finset.univ fairBit reverse) =
        k*T*Real.log 2 ↔ klDivergence Finset.univ fairBit reverse = 0 by
          rw [mul_add, mul_one, add_eq_left, mul_eq_zero, or_iff_right pos.ne'],
      klDivergence_eq_zero_iff fairBit_isProbabilityOn law support]
    exact ⟨fun h => funext fun b => (h b (Finset.mem_univ _)).symm, fun h _ _ => by rw [h]⟩

/-- Units of 10⁻²¹ joules, using the SI numerical value of k at 300 K. -/
theorem landauer_300K :
    2.865 < (1.380649 * 300 / 100) * Real.log 2 ∧
      (1.380649 * 300 / 100) * Real.log 2 < 2.875 := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- A lower bound on mean heat permits individual trajectories below it.
The two equiprobable trajectories exchange opposite deviations about the bound. -/
theorem mean_heat_does_not_bound_each_trial {limit : ℝ} (positive : 0 < limit) :
    ∃ q₁ q₂ : ℝ, (q₁ + q₂)/2 = limit ∧ q₁ < limit ∧ limit < q₂ := by
  exact ⟨0, 2*limit, by ring, positive, by linarith⟩

/-- With a symmetric binary memory, final wrong-well probability ε and no
usable side information, the entropy loss in nats is log 2 minus binEntropy ε. -/
theorem partial_reset_heat {T k Q ε : ℝ} (bath : 0 < T)
    (entropyBalance : 0 ≤ k * (Real.binEntropy ε - Real.log 2) + Q / T) :
    k*T*(Real.log 2 - Real.binEntropy ε) ≤ Q ∧
    k*T*(Real.log 2 - Real.binEntropy 0) = k*T*Real.log 2 ∧
    k*T*(Real.log 2 - Real.binEntropy (1/2)) = 0 := by
  have := (le_div_iff₀ bath).mp
    (show k * (Real.log 2 - Real.binEntropy ε) ≤ Q/T by linarith)
  exact ⟨by linarith, by simp, by simp [one_div]⟩

/-- A reversible microscopic permutation exchanges a one-state macrocell and
one member of a two-state macrocell. Both signs of the count change occur. -/
theorem reversible_histories_opposite_arrows :
    ∃ (step : Equiv.Perm (Fin 3)) (observe : Fin 3 → Bool),
      let count := fun i => (Finset.univ.filter (fun j => observe j = observe i)).card
      Function.Involutive step ∧ count 0 < count (step 0) ∧ count (step 1) < count 1 := by
  refine ⟨Equiv.swap 0 1, fun i => decide (i ≠ 0), fun i => Equiv.swap_apply_self _ _ i, ?_, ?_⟩
    <;> decide

/-- One matched history fails to distinguish a tracking record from a preset
display. A perturbation with a different crossing count separates them. -/
theorem preset_display_test (initial baseline : ℤ) :
    let record := fun crossings => initial + crossings
    let preset := fun _ : ℤ => initial + baseline
    record baseline = preset baseline ∧
      ∀ changed, changed ≠ baseline → record changed ≠ preset changed := by
  refine ⟨rfl, ?_⟩
  intro changed change
  exact fun same => change (add_left_cancel same)

/-- A unit step from zero, a positive relaxation time and a half-height threshold. -/
theorem sensor_threshold {τ : ℝ} (relaxation : 0 < τ) (t : ℝ) :
    1 - Real.exp (-t/τ) = 1/2 ↔ t = τ * Real.log 2 := by
  have half : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
  constructor
  · intro h
    have he : Real.exp (-t/τ) = Real.exp (-Real.log 2) := by rw [half]; linarith
    have := (div_eq_iff relaxation.ne').mp (Real.exp_injective he)
    linarith
  · rintro rfl
    rw [show -(τ * Real.log 2) / τ = -Real.log 2 by field_simp, half]
    ring

theorem sensor_deadlines :
    1.4855 < 2 * Real.log 2 + 0.1 ∧ 2 * Real.log 2 + 0.1 < 1.4865 ∧
    0.4465 < 0.5 * Real.log 2 + 0.1 ∧ 0.5 * Real.log 2 + 0.1 < 0.4475 := by
  have lo := Real.log_two_gt_d9
  have hi := Real.log_two_lt_d9
  constructor <;> (repeat' constructor) <;> linarith

/-- The memory equation admits a family of initial traces. The prediction at
one relaxation half-time fixes the initial trace to zero. -/
theorem sensor_initial_trace {τ : ℝ} (relaxation : 0 < τ) (initial : ℝ) :
    1 - (1-initial) * Real.exp (-(τ * Real.log 2)/τ) = 1/2 ↔ initial = 0 := by
  have half := (sensor_threshold relaxation (τ * Real.log 2)).2 rfl
  constructor <;> intro h <;> nlinarith

/-- Every initial trace yields a solution of the stated relaxation equation. -/
theorem sensor_step_solution {τ : ℝ} (relaxation : 0 < τ) (initial t : ℝ) :
    let trace := fun u : ℝ => 1 - (1-initial) * Real.exp (-u/τ)
    trace 0 = initial ∧ τ * deriv trace t = 1 - trace t := by
  let trace := DynamicalSystemsAndControl.relax τ⁻¹ 1 initial
  have same : (fun u : ℝ => 1 - (1-initial) * Real.exp (-u/τ)) = trace := by
    funext u
    simp only [trace, DynamicalSystemsAndControl.relax, DynamicalSystemsAndControl.decay,
      div_eq_mul_inv, neg_mul, mul_comm u τ⁻¹]
    ring
  change (fun u : ℝ => 1 - (1-initial) * Real.exp (-u/τ)) 0 = initial ∧
    τ * deriv (fun u : ℝ => 1 - (1-initial) * Real.exp (-u/τ)) t =
      1 - (fun u : ℝ => 1 - (1-initial) * Real.exp (-u/τ)) t
  rw [same]
  refine ⟨DynamicalSystemsAndControl.relax_zero .., ?_⟩
  change τ * deriv (DynamicalSystemsAndControl.relax τ⁻¹ 1 initial) t = 1 - trace t
  rw [(DynamicalSystemsAndControl.hasDerivAt_relax τ⁻¹ 1 initial t).deriv]
  change τ * (-τ⁻¹ * (trace t - 1)) = 1 - trace t
  field_simp [relaxation.ne']
  ring

end QuantumAndThermal

section CosmicHistory

/-- Fixed comoving separation. The derivative does not include a peculiar velocity. -/
theorem hubble_flow {a : ℝ → ℝ} {t rate : ℝ} (χ : ℝ)
    (velocity : HasDerivAt a rate t) (scale : 0 < a t) :
    HasDerivAt (fun u => a u * χ) ((rate / a t) * (a t * χ)) t := by
  convert velocity.mul_const χ using 1
  field_simp

/-- The present-day normalization is required by the flat three-constituent model. -/
noncomputable def friedmannRatio (r m Λ a : ℝ) : ℝ := r / a^4 + m / a^3 + Λ

theorem friedmann_today_and_doubling (r m Λ : ℝ) :
    (friedmannRatio r m Λ 1 = 1 ↔ r + m + Λ = 1) ∧
    friedmannRatio r m Λ 2 = r / 16 + m / 8 + Λ := by
  norm_num [friedmannRatio]

theorem last_scattering_example :
    let a : ℝ := 1 / (1 + 1100)
    2.7255 / a = 3000.7755 := by norm_num

/-- Substitution of a power-law mode in the flat dust perturbation equation,
with H = 2/(3t) and 4πGρ = 2/(3t²), gives growing and decaying branches. -/
theorem dust_growth_indices (p : ℝ) :
    p * (p - 1) + 4*p/3 = 2/3 ↔ p = 2/3 ∨ p = -1 := by
  constructor
  · intro mode
    have factors : (p - 2/3)*(p + 1) = 0 := by linarith only [mode]
    rcases mul_eq_zero.mp factors with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Differentiate the power law twice on positive cosmic time. In a flat
pressureless background the full differential equation has just these two
power-law indices. Other solutions can be linear combinations of the modes. -/
theorem dust_power_law {t : ℝ} (time : 0 < t) (p : ℝ) :
    let δ := fun s : ℝ => s ^ p
    deriv (deriv δ) t + 2 * (2/(3*t)) * deriv δ t = (2/(3*t^2)) * δ t ↔
      p = 2/3 ∨ p = -1 := by
  dsimp only
  rw [Real.deriv_rpow_const', deriv_const_mul_field, Real.deriv_rpow_const,
    Real.rpow_sub_one time.ne' (p-1), ← dust_growth_indices]
  simp only [Real.rpow_sub_one time.ne' p]
  field_simp [time.ne', (Real.rpow_pos_of_pos time p).ne']
  constructor <;> intro h <;> linarith only [h]

/-- The constant cosmological-constant curve in the two-parameter family is unique. -/
theorem constant_dark_energy (w₀ wₐ : ℝ) :
    (∀ a : ℝ, 0 < a → w₀ + wₐ * (1 - a) = -1) ↔ w₀ = -1 ∧ wₐ = 0 := by
  constructor
  · intro curve
    have today := curve 1 (by norm_num)
    have earlier := curve (1/2) (by norm_num)
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    simp

/-- Scaling concerns magnitude. A vanishing perturbation remains zero for every y. -/
theorem relevant_and_irrelevant {b v : ℝ} (coarser : 1 < b) (perturbed : v ≠ 0) (y : ℝ) :
    (0 < y → |v| < |b^y * v|) ∧ (y < 0 → |b^y * v| < |v|) := by
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) y)]
  constructor
  · intro pos
    simpa using mul_lt_mul_of_pos_right (Real.one_lt_rpow coarser pos) (abs_pos.mpr perturbed)
  · intro neg
    simpa using mul_lt_mul_of_pos_right (Real.rpow_lt_one_of_one_lt_of_neg coarser neg)
      (abs_pos.mpr perturbed)

noncomputable def rayleigh (g α ΔT d ν κ : ℝ) := g * α * ΔT * d^3 / (ν * κ)

/-- Same material, forcing and boundaries. Doubling the depth multiplies Ra by eight. -/
theorem rayleigh_crossing (g α ΔT d ν κ critical : ℝ)
    (below : rayleigh g α ΔT d ν κ < critical)
    (enough : critical < 8 * rayleigh g α ΔT d ν κ) :
    rayleigh g α ΔT d ν κ < critical ∧ critical < rayleigh g α ΔT (2*d) ν κ := by
  have scale : rayleigh g α ΔT (2*d) ν κ = 8 * rayleigh g α ΔT d ν κ := by unfold rayleigh; ring
  exact ⟨below, scale.symm ▸ enough⟩

noncomputable abbrev freeEnergy := DynamicalSystemsAndControl.freeEnergy

/-- The Landau polynomial differentiated along both magnetization and field.
The last term is the work contribution from changing the external field. -/
theorem landau_path_derivative {m h : ℝ → ℝ} {t dm dh : ℝ} (r u : ℝ)
    (magnetization : HasDerivAt m dm t) (field : HasDerivAt h dh t) :
    HasDerivAt (fun s => freeEnergy r u (h s) (m s))
      ((r*m t + u*(m t)^3 - h t)*dm - m t*dh) t :=
  DynamicalSystemsAndControl.landau_path_derivative r u magnetization field

theorem landau_single_well {r u : ℝ} (quadratic : 0 < r) (quartic : 0 < u)
    {m : ℝ} (away : m ≠ 0) : freeEnergy r u 0 0 < freeEnergy r u 0 m := by
  simp [freeEnergy, DynamicalSystemsAndControl.freeEnergy]
  have := sq_pos_of_ne_zero away
  positivity

/-- The gap above the ordered zero-field ground energy is a nonnegative square.
Equality characterizes both minimizers and excludes all other magnetizations. -/
theorem landau_double_well {r u : ℝ} (ordered : r < 0) (quartic : 0 < u) (m : ℝ) :
    let q := Real.sqrt (-r/u)
    freeEnergy r u 0 q ≤ freeEnergy r u 0 m ∧
      (freeEnergy r u 0 m = freeEnergy r u 0 q ↔ m = q ∨ m = -q) :=
  DynamicalSystemsAndControl.landau_double_well ordered quartic m

/-- The negative-magnetization stationary point loses curvature on the increasing branch. -/
theorem spinodal_field {m h : ℝ} (negativeBranch : m < 0)
    (stationary : m^3-m-h = 0) (flat : 3*m^2-1 = 0) :
    h = 2/(3 * Real.sqrt 3) ∧ 0.3845 < h ∧ h < 0.3855 := by
  have field := DynamicalSystemsAndControl.negative_fold_field negativeBranch
    ((DynamicalSystemsAndControl.hasDerivAt_V h m).deriv.trans stationary)
    ((DynamicalSystemsAndControl.landau_curvature h m).deriv.trans flat)
  refine ⟨field, ?_⟩
  rw [field]
  have root := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have pos : 0 < 3 * Real.sqrt 3 := by positivity
  exact ⟨(lt_div_iff₀ pos).2 (by nlinarith), (div_lt_iff₀ pos).2 (by nlinarith)⟩

/-- At fixed field a positive mobility dissipates energy. At a stationary
point the derivative vanishes, and a changing field contributes external work. -/
theorem driven_landau_rate (Γ slope m fieldRate : ℝ) (mobility : 0 < Γ) :
    slope * (-Γ*slope) - m*fieldRate ≤ -(m*fieldRate) ∧
    (slope * (-Γ*slope) < 0 ↔ slope ≠ 0) := by
  have loss : 0 ≤ Γ * slope^2 := mul_nonneg mobility.le (sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  constructor
  · rintro h rfl
    simp at h
  · intro moving
    nlinarith [mul_pos mobility (sq_pos_of_ne_zero moving)]

section LandauPulse

open DynamicalSystemsAndControl

/-- A triangular velocity pulse on the unit time interval. Each half has area one. -/
private noncomputable def pulseVelocity (t : ℝ) : ℝ := max 0 (min (8*t) (8*(1-t)))

/-- Magnetization starts at the negative well and accumulates the pulse velocity. -/
noncomputable def pulseMagnetization (t : ℝ) : ℝ := -1 + ∫ s in 0..t, pulseVelocity s

/-- Prescribed applied field for the unit-mobility quartic. Both terms are
functions of time fixed by the triangular pulse. -/
noncomputable def pulseField (t : ℝ) : ℝ :=
  pulseVelocity t + pulseMagnetization t ^ 3 - pulseMagnetization t

private theorem pulseVelocity_rising {t : ℝ} (ht : t ∈ Icc 0 (1/2 : ℝ)) :
    pulseVelocity t = 8*t := by
  rw [pulseVelocity, min_eq_left (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]

private theorem pulseVelocity_falling {t : ℝ} (ht : t ∈ Icc (1/2 : ℝ) 1) :
    pulseVelocity t = 8*(1-t) := by
  rw [pulseVelocity, min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]

private theorem pulseVelocity_off {t : ℝ} (ht : 1 ≤ t) : pulseVelocity t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem continuous_pulseVelocity : Continuous pulseVelocity := by
  unfold pulseVelocity
  fun_prop

private theorem pulseMotion (t : ℝ) : HasDerivAt pulseMagnetization (pulseVelocity t) t :=
  (continuous_pulseVelocity.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (-1)

private theorem pulse_displacement :
    pulseMagnetization (1/2) = 0 ∧ ∀ t : ℝ, 1 ≤ t → pulseMagnetization t = 1 := by
  have hv := continuous_pulseVelocity
  have rise : ∫ s in (0:ℝ)..1/2, pulseVelocity s = 1 := calc
    _ = ∫ s in (0:ℝ)..1/2, 8*s := intervalIntegral.integral_congr (by
      rw [uIcc_of_le (by norm_num)]; exact fun _ => pulseVelocity_rising)
    _ = 1 := by rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  have fall : ∫ s in (1/2:ℝ)..1, pulseVelocity s = 1 := calc
    _ = ∫ s in (1/2:ℝ)..1, 8*(1-s) := intervalIntegral.integral_congr (by
      rw [uIcc_of_le (by norm_num)]; exact fun _ => pulseVelocity_falling)
    _ = 1 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (f := fun _ : ℝ => 1) (g := fun s => s) (continuous_const.intervalIntegrable ..)
        (continuous_id.intervalIntegrable ..), integral_id, intervalIntegral.integral_const]
      norm_num
  refine ⟨by norm_num [pulseMagnetization, rise], fun t ht => ?_⟩
  have hold : ∫ s in (1:ℝ)..t, pulseVelocity s = 0 := calc
    _ = ∫ _ in (1:ℝ)..t, (0:ℝ) := intervalIntegral.integral_congr (by
      rw [uIcc_of_le ht]; exact fun _ hs => pulseVelocity_off hs.1)
    _ = 0 := by simp
  rw [pulseMagnetization, ← intervalIntegral.integral_add_adjacent_intervals
    (hv.intervalIntegrable 0 1) (hv.intervalIntegrable 1 t),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hv.intervalIntegrable 0 (1/2)) (hv.intervalIntegrable (1/2) 1), rise, fall, hold]
  norm_num

private theorem continuous_pulseMagnetization : Continuous pulseMagnetization :=
  continuous_iff_continuousAt.mpr fun t => (pulseMotion t).continuousAt

private theorem pulse_field_monotonicity :
    StrictMonoOn pulseField (Icc 0 (1/2)) ∧ StrictAntiOn pulseField (Icc (1/2) 1) := by
  have hm := continuous_pulseMagnetization
  have cont {v : ℝ → ℝ} (hc : Continuous v) :
      Continuous (fun t => v t + pulseMagnetization t^3 - pulseMagnetization t) :=
    (hc.fun_add (hm.fun_pow 3)).fun_sub hm
  have ordered : Monotone pulseMagnetization := monotone_of_hasDerivAt_nonneg pulseMotion
    (fun _ => le_max_left ..)
  have rate {v : ℝ → ℝ} {a t : ℝ} (dv : HasDerivAt v a t) :
      deriv (fun s => v s + pulseMagnetization s ^ 3 - pulseMagnetization s) t =
        a + 3 * pulseMagnetization t ^ 2 * pulseVelocity t - pulseVelocity t := by
    simpa using ((dv.fun_add ((pulseMotion t).fun_pow 3)).fun_sub (pulseMotion t)).deriv
  constructor
  · have eqRise : EqOn pulseField (fun t => 8*t + pulseMagnetization t^3 - pulseMagnetization t)
        (Icc 0 (1/2)) := fun t ht => by rw [pulseField, pulseVelocity_rising ht]
    apply eqRise.congr_strictMonoOn.mpr
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (cont (v := fun t => 8*t) (by fun_prop)).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [rate ((hasDerivAt_id' t).const_mul 8), pulseVelocity_rising ⟨ht.1.le, ht.2.le⟩]
    nlinarith only [ht.2, mul_nonneg (sq_nonneg (pulseMagnetization t)) ht.1.le]
  · have eqFall : EqOn pulseField
        (fun t => 8*(1-t) + pulseMagnetization t^3 - pulseMagnetization t) (Icc (1/2) 1) :=
      fun t ht => by rw [pulseField, pulseVelocity_falling ht]
    apply eqFall.congr_strictAntiOn.mpr
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
      (cont (v := fun t => 8*(1-t)) (by fun_prop)).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    have lo := ordered ht.1.le
    have hi := ordered ht.2.le
    rw [pulse_displacement.1] at lo
    rw [pulse_displacement.2 1 le_rfl] at hi
    have sq : pulseMagnetization t ^ 2 ≤ 1 := by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
    rw [rate (((hasDerivAt_id' t).const_sub 1).const_mul 8), pulseVelocity_falling ⟨ht.1.le, ht.2.le⟩]
    nlinarith only [ht.1, mul_nonneg (sub_nonneg.mpr sq) (sub_nonneg.mpr ht.2.le)]

/-- Chapter 7's scalar return experiment. Starting in the negative zero-field well,
the field rises past the negative-branch spinodal and falls continuously to zero.
The same trajectory solves the Landau gradient equation through the switch and
remains in the positive zero-field minimum for every time after release. -/
theorem scalar_landau_remanence :
    IsIntegralCurve pulseMagnetization (fun t x => -deriv (V (pulseField t)) x) ∧
    Continuous pulseField ∧ pulseField 0 = 0 ∧ pulseMagnetization 0 = -1 ∧
    StrictMonoOn pulseField (Icc 0 (1/2)) ∧ StrictAntiOn pulseField (Icc (1/2) 1) ∧
    2 / (3 * Real.sqrt 3) < pulseField (1/2) ∧
    ∀ t : ℝ, 1 ≤ t → pulseField t = 0 ∧ pulseMagnetization t = 1 ∧
      IsMinOn (V 0) univ (pulseMagnetization t) := by
  have hm := continuous_pulseMagnetization
  have m0 : pulseMagnetization 0 = -1 := by simp [pulseMagnetization]
  obtain ⟨mid, held⟩ := pulse_displacement
  obtain ⟨rise, fall⟩ := pulse_field_monotonicity
  refine ⟨fun t => ?_, (continuous_pulseVelocity.add (hm.pow 3)).sub hm,
    by norm_num [pulseField, pulseVelocity, m0], m0, rise, fall, ?_, fun t ht => ?_⟩
  · dsimp only
    rw [(hasDerivAt_V _ _).deriv]
    exact (pulseMotion t).congr_deriv (by unfold pulseField; ring)
  · have root : 1 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    norm_num [pulseField, pulseVelocity, mid]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  · rw [pulseField, pulseVelocity_off ht, held t ht]
    exact ⟨by norm_num, rfl, (zero_field_minimizer_iff 1).2 (Or.inr rfl)⟩

end LandauPulse

/-- An ideal relay separates history dependence from claims about a particular
material mechanism. At zero field it retains either of two earlier switchings. -/
theorem relay_remanence :
    let relax := fun (h : ℤ) (old : Bool) =>
      if 1 ≤ h then true else if h ≤ -1 then false else old
    ∀ start, relax 0 (relax 1 start) ≠ relax 0 (relax (-1) start) := by decide

/-- The extra Schwarzschild geometric premise is A(M) proportional to M². -/
theorem schwarzschild_doubling (areaCoeff entropyCoeff tempCoeff M : ℝ) :
    entropyCoeff * (areaCoeff * (2*M)^2) = 4 * (entropyCoeff * (areaCoeff * M^2)) ∧
    tempCoeff / (2*M) = (tempCoeff / M)/2 := by
  constructor <;> ring

/-- The scales defined by the three radical formulas obey c tP = ℓP and
mP ℓP = ℏ/c. Their dimensions supply no minimum-length postulate. -/
theorem planck_scale_relations {ℏ G c : ℝ} (quantum : 0 < ℏ) (gravity : 0 < G) (light : 0 < c) :
    let len := Real.sqrt (ℏ * G / c^3)
    let time := Real.sqrt (ℏ * G / c^5)
    let mass := Real.sqrt (ℏ * c / G)
    c*time = len ∧ mass*len = ℏ/c := by
  dsimp only
  constructor
  · calc
      _ = Real.sqrt (c^2) * Real.sqrt (ℏ*G/c^5) := by rw [Real.sqrt_sq light.le]
      _ = _ := by rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp
  · rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (div_nonneg quantum.le light.le)]
    congr 1
    field_simp

/-- Central SI inputs. Pulling powers of ten outside the radicals gives
length in 10⁻³⁵ m, time in 10⁻⁴⁴ s and mass in 10⁻⁸ kg. G is a measured input. -/
theorem planck_scale_rounding :
    let reduced := (6.62607015 : ℝ) / (2 * Real.pi)
    let light : ℝ := 2.99792458
    let gravity : ℝ := 6.67430
    let len := Real.sqrt (10 * reduced * gravity / light^3)
    let time := Real.sqrt (1000 * reduced * gravity / light^5)
    let mass := Real.sqrt (10 * reduced * light / gravity)
    (1.61625 < len ∧ len < 1.61635) ∧ (5.39115 < time ∧ time < 5.39125) ∧
      (2.17635 < mass ∧ mass < 2.17645) := by
  let reduced := (6.62607015 : ℝ) / (2 * Real.pi)
  have lo : 1.0545715 < reduced := (lt_div_iff₀ (by positivity)).2 (by linarith [Real.pi_lt_d6])
  have hi : reduced < 1.0545722 := (div_lt_iff₀ (by positivity)).2 (by linarith [Real.pi_gt_d6])
  dsimp only
  rw [← show reduced = 6.62607015 / (2 * Real.pi) from rfl]
  refine ⟨⟨Real.lt_sqrt_of_sq_lt ?_, (Real.sqrt_lt' (by norm_num)).2 ?_⟩,
    ⟨Real.lt_sqrt_of_sq_lt ?_, (Real.sqrt_lt' (by norm_num)).2 ?_⟩,
    ⟨Real.lt_sqrt_of_sq_lt ?_, (Real.sqrt_lt' (by norm_num)).2 ?_⟩⟩
  all_goals
    first
    | apply (lt_div_iff₀ (by norm_num)).2
      linarith only [lo]
    | apply (div_lt_iff₀ (by norm_num)).2
      linarith only [hi]

/-- A change of resonance strength contributes its own prefactor ratio.
At fixed positive thermal energy, the printed exponential is the whole rate
ratio precisely when the prefactor is unchanged. -/
theorem resonance_ratio_iff_fixed_prefactor {A B thermal : ℝ} (initial : 0 < A)
    (temperature : 0 < thermal) (energy shift : ℝ) :
    (B * Real.exp (-(energy+shift)/thermal)) / (A * Real.exp (-energy/thermal)) =
        Real.exp (-shift/thermal) ↔ B = A := by
  have exponent : -(energy+shift)/thermal = -energy/thermal + -shift/thermal := by
    field_simp [temperature.ne']
    ring
  rw [exponent, Real.exp_add, div_eq_iff (mul_ne_zero initial.ne' (Real.exp_ne_zero _))]
  constructor
  · intro rates
    exact mul_right_cancel₀ (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))
      (rates.trans (by ring))
  · rintro rfl
    ring

theorem resonance_suppression {shift k T : ℝ} (up : 0 < shift) (boltzmann : 0 < k)
    (thermal : 0 < T) : 0 < Real.exp (-shift/(k*T)) ∧ Real.exp (-shift/(k*T)) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos up) (by positivity))⟩

/-- Normalized interval lengths in the sampled coordinate. Positivity of both
domain lengths and monotonicity of log make these legitimate nested intervals. -/
theorem uniform_and_log_uniform_weights :
    volume.real (Icc (1:ℝ) 2) / volume.real (Icc (1:ℝ) 100) = 1/99 ∧
    volume.real (Icc (Real.log 1) (Real.log 2)) /
      volume.real (Icc (Real.log 1) (Real.log 100)) = Real.log 2 / Real.log 100 ∧
    (1:ℝ)/99 < Real.log 2 / Real.log 100 := by
  have pos₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pos₁₀₀ : 0 < Real.log 100 := Real.log_pos (by norm_num)
  rw [Real.log_one]
  simp only [Real.volume_real_Icc_of_le (by norm_num : (1:ℝ) ≤ 2),
    Real.volume_real_Icc_of_le (by norm_num : (1:ℝ) ≤ 100),
    Real.volume_real_Icc_of_le pos₂.le, Real.volume_real_Icc_of_le pos₁₀₀.le, sub_zero]
  refine ⟨by norm_num, trivial, (div_lt_div_iff₀ (by norm_num) pos₁₀₀).mpr ?_⟩
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 100) (by norm_num : (100:ℝ) < 2^99)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

/-- Boltzmann's constant in units of 10⁻⁴ eV/K is 1.380649/1.602176634.
At 10⁸ K the thermal energy in keV is ten times this number. -/
theorem carbon_resonance_example :
    let ratio := Real.exp (-(10 : ℝ) / (10 * (1.380649 / 1.602176634)))
    0.305 < ratio ∧ ratio < 0.315 := by
  dsimp
  constructor
  · calc
      _ < Real.exp (-1.161) := by dyadic_interval [prec := 24]
      _ < _ := Real.exp_lt_exp.mpr (by norm_num)
  · calc
      _ < Real.exp (-1.160) := Real.exp_lt_exp.mpr (by norm_num)
      _ < _ := by dyadic_interval [prec := 24]

/-- In the uniform unit square a vertical slice of the viable band runs between
the clipped endpoints. Open horizontal edges have Lebesgue measure zero. -/
theorem uniform_square_band {r : ℝ} (positive : 0 < r) (narrow : r ≤ 1/2) :
    (volume.prod volume) {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ |p.1-p.2| < r} =
      ENNReal.ofReal (2*r-r^2) := by
  let lo := fun x : ℝ => max 0 (x-r)
  let hi := fun x : ℝ => min 1 (x+r)
  have cl : Continuous lo := continuous_const.max (continuous_id.sub continuous_const)
  have ch : Continuous hi := continuous_const.min (continuous_id.add continuous_const)
  have region : {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ |p.1-p.2| < r} =
      regionBetween lo hi (Icc 0 1) := by
    ext ⟨x,y⟩
    simp only [regionBetween, lo, hi, mem_ofPred_eq, mem_Ioo, mem_Icc, max_lt_iff, lt_min_iff,
      abs_lt]
    constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [region, volume_regionBetween_eq_integral cl.continuousOn.integrableOn_Icc
    ch.continuousOn.integrableOn_Icc measurableSet_Icc]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have integrable (a b : ℝ) : IntervalIntegrable (hi - lo) volume a b :=
      (ch.sub cl).intervalIntegrable ..
    rw [← intervalIntegral.integral_add_adjacent_intervals (integrable 0 r) (integrable r 1),
      ← intervalIntegral.integral_add_adjacent_intervals (integrable r (1-r)) (integrable (1-r) 1)]
    have left : (∫ x in 0..r, (hi-lo) x) = ∫ x in 0..r, x+r := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le positive.le] at hx
      simp [hi, lo, min_eq_right (by linarith [hx.2] : x+r ≤ 1),
        max_eq_left (by linarith [hx.2] : x-r ≤ 0)]
    have middle : (∫ x in r..(1-r), (hi-lo) x) = ∫ _ in r..(1-r), 2*r := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      simp only [hi, lo, Pi.sub_apply, min_eq_right (by linarith [hx.2] : x+r ≤ 1),
        max_eq_right (by linarith [hx.1] : 0 ≤ x-r)]
      ring
    have right : (∫ x in (1-r)..1, (hi-lo) x) = ∫ x in (1-r)..1, (1+r)-x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      simp only [hi, lo, Pi.sub_apply, min_eq_left (by linarith [hx.1] : 1 ≤ x+r),
        max_eq_right (by linarith [hx.1] : 0 ≤ x-r)]
      ring
    rw [left, middle, right, intervalIntegral.integral_add (f := fun x : ℝ => x) (g := fun _ => r)
      (continuous_id.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..), intervalIntegral.integral_sub
      (f := fun _ : ℝ => 1+r) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · intro x hx
    exact max_le (le_min (by norm_num) (by linarith [hx.1])) (le_min (by linarith [hx.2]) (by linarith))

theorem square_band_one_percent :
    (volume.prod volume) {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ |p.1-p.2| < 0.01} =
      ENNReal.ofReal 0.0199 := by
  rw [uniform_square_band (by norm_num) (by norm_num)]
  norm_num

/-- Under independent uniform marginals on the closed unit interval, the
band's area is its probability. Changing endpoints here is justified by
Lebesgue nullity, a property that other priors need not share. -/
theorem uniform_square_probability :
    let marginal := volume.restrict (Icc (0 : ℝ) 1)
    IsProbabilityMeasure marginal ∧
      (marginal.prod marginal) {p : ℝ × ℝ | |p.1-p.2| < 0.01} = ENNReal.ofReal 0.0199 := by
  dsimp only
  constructor
  · constructor
    simp [Real.volume_Icc]
  · have edge : volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ioo 0 1) :=
      restrict_Ioo_eq_restrict_Icc.symm
    have band : MeasurableSet {p : ℝ × ℝ | |p.1-p.2| < 0.01} :=
      (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
    calc
      _ = ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
          {p : ℝ × ℝ | |p.1-p.2| < 0.01} := by
        rw [edge]
      _ = _ := by
        rw [Measure.prod_restrict, Measure.restrict_apply band]
        convert square_band_one_percent using 2
        ext p
        exact ⟨fun ⟨dist, x, y⟩ => ⟨x, y, dist⟩, fun ⟨x, y, dist⟩ => ⟨dist, x, y⟩⟩

/-- A prior on the diagonal gives full mass to the same tolerance condition. -/
theorem diagonal_prior_band (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ} (positive : 0 < r) :
    μ.map (fun x => (x,x)) {p : ℝ × ℝ | |p.1-p.2| < r} = 1 := by
  have ht : MeasurableSet {p : ℝ × ℝ | |p.1-p.2| < r} :=
    (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
  have diag : Measurable (fun x : ℝ => (x,x)) := measurable_id.prodMk measurable_id
  rw [Measure.map_apply diag ht]
  simp [Set.preimage, positive]

/-- Independence alone permits a different answer even with both coordinates
in the displayed square: two independent fixed midpoints always meet the target. -/
theorem independent_nonuniform_band :
    ((Measure.dirac (1/2 : ℝ)).prod (Measure.dirac (1/2 : ℝ)))
      {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ |p.1-p.2| < 0.01} = 1 := by
  rw [Measure.dirac_prod_dirac]
  apply Measure.dirac_apply_of_mem
  norm_num [mem_Icc, mem_Ioo]

/-- For every prescribed band probability there are independent coordinates
in the closed unit square realizing it. Both possible y values are interior,
so the counterexample is insensitive to the boundary convention. -/
theorem independent_square_band_any_weight (p : unitInterval) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ (Icc 0 1) = 1 ∧ ν (Icc 0 1) = 1 ∧
      (μ.prod ν).real {q : ℝ × ℝ | |q.1-q.2| < 0.01} = (p : ℝ) := by
  let x : ℝ := 1/2
  let y : ℝ := 3/4
  refine ⟨Measure.dirac x, ProbabilityTheory.bernoulliMeasure x y p,
    inferInstance, inferInstance, Measure.dirac_apply_of_mem (by norm_num [x]), ?_, ?_⟩
  · apply ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_mem p measurableSet_Icc
      <;> norm_num [x, y]
  · have band : MeasurableSet {q : ℝ × ℝ | |q.1-q.2| < 0.01} :=
      (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
    rw [Measure.dirac_prod, map_measureReal_apply (f := Prod.mk x) (by fun_prop) band]
    apply ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
    · exact (isOpen_lt (continuous_const.sub continuous_id).abs continuous_const).measurableSet
    · change |x-x| < (0.01 : ℝ)
      norm_num
    · change ¬ |x-y| < (0.01 : ℝ)
      norm_num [x, y]

end CosmicHistory

end DDF.PhysicsAndCosmology
