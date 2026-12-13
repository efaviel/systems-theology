import DDF.Foundations.ModalAndOntology
import DDF.Reality.GroundAndContingency
import DDF.Extensions.FineTuningAndMeasureProblems

/-!
# Physical laws, boundary data and stability windows

A total discrete evolution rule supplies an initial value problem for every
law, parameter and boundary state in its domain. Semantic consequence quantifies
over the solutions of these problems. A restriction on which inputs can be
actual is a separate premise. Observations can impose further restrictions.

The scalar example uses decay of perturbations as a stipulated physical
prerequisite for a life-permitting regime. Its probability is evaluated under
specified measures. An ensemble consists of a map from seeds to physical
outputs and a probability law on the seeds.
-/

namespace DDF.Physics.PhysicalLawContingencyAndFineTuning

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval
open DDF.Foundations.ModalAndOntology (KripkeFrame no_readout_of_collision)
open DDF.Reality.GroundAndContingency (GroundingFrame Contingent GroundingAdequacy
  contingentAt contingent_iff_universal_contingentAt)
open DDF.Extensions.FineTuningAndMeasureProblems (uniformParameter)

section Evolution

variable {Law Param State : Type*}

/-- A law label chooses a family of updates, calibrated by dimensionless parameters. -/
abbrev Dynamics (Law Param State : Type*) := Law → Param → State → State

structure InitialProblem (Law Param State : Type*) where
  law : Law
  parameter : Param
  boundary : State

def InitialProblem.setting (c : InitialProblem Law Param State) : Law × Param :=
  (c.law, c.parameter)

variable (D : Dynamics Law Param State)

def trajectory (c : InitialProblem Law Param State) : ℕ → State
  | 0 => c.boundary
  | n + 1 => D c.law c.parameter (trajectory c n)

/-- A history satisfies the boundary equation and every local evolution equation. -/
def Solves (c : InitialProblem Law Param State) (u : ℕ → State) : Prop :=
  u 0 = c.boundary ∧ ∀ n, u (n + 1) = D c.law c.parameter (u n)

theorem solves_iff (c : InitialProblem Law Param State) (u : ℕ → State) :
    Solves D c u ↔ u = trajectory D c := by
  constructor
  · rintro ⟨h₀, step⟩
    funext n
    induction n with
    | zero => exact h₀
    | succ n ih => rw [step, ih, trajectory]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

/-- Time translation restarts the same law at the evolved boundary. -/
theorem trajectory_restart (c : InitialProblem Law Param State) (m n : ℕ) :
    trajectory D c (m + n) =
      trajectory D { c with boundary := trajectory D c m } n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (D c.law c.parameter) ih

theorem unique_history (c : InitialProblem Law Param State) : ∃! u, Solves D c u :=
  ⟨trajectory D c, (solves_iff D c _).2 rfl, fun u => (solves_iff D c u).1⟩

/-- The menu specifies which settings the meta-level premises allow.
An input assertion follows if it holds in every solution with an allowed setting. -/
def EntailsInput (menu : Set (Law × Param)) (P : InitialProblem Law Param State → Prop) : Prop :=
  ∀ c u, c.setting ∈ menu → Solves D c u → P c

/-- Eliminating the history leaves exactly the original range of inputs. -/
theorem entailsInput_iff (menu : Set (Law × Param)) (P : InitialProblem Law Param State → Prop) :
    EntailsInput D menu P ↔ ∀ c, c.setting ∈ menu → P c := by
  constructor
  · intro h c hc
    obtain ⟨u, hu, _⟩ := unique_history D c
    exact h c u hc hu
  · exact fun h c _ hc _ => h c hc

/-- With at least one allowed solution, deduction singles out a nominated
setting exactly when the meta-level menu already singles it out. -/
theorem selects_setting_iff [Nonempty State] {menu : Set (Law × Param)}
    {a : Law × Param} (ha : a ∈ menu) :
    EntailsInput D menu (fun c => c.setting = a) ↔ menu = {a} := by
  rw [entailsInput_iff]
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty State›
    exact Set.Subset.antisymm (fun b hb => h ⟨b.1, b.2, x⟩ hb) (singleton_subset_iff.mpr ha)
  · rintro rfl c hc
    exact hc

/-- Both alternatives have unique futures from the same boundary. The equations
and the common menu fail to entail the actuality of either setting. -/
theorem law_internal_incompleteness {menu : Set (Law × Param)} {a b : Law × Param}
    (ha : a ∈ menu) (hb : b ∈ menu) (hab : a ≠ b) (x : State) :
    (∃! u, Solves D ⟨a.1, a.2, x⟩ u) ∧ (∃! u, Solves D ⟨b.1, b.2, x⟩ u) ∧
      ¬ EntailsInput D menu (fun c => c.setting = a) ∧
      ¬ EntailsInput D menu (fun c => c.setting = b) := by
  refine ⟨unique_history D _, unique_history D _, ?_, ?_⟩
  · exact fun h => hab ((entailsInput_iff D _ _).1 h ⟨b.1, b.2, x⟩ hb).symm
  · exact fun h => hab ((entailsInput_iff D _ _).1 h ⟨a.1, a.2, x⟩ ha)

/-- Even a singleton menu leaves a choice of boundary when distinct states exist. -/
theorem boundary_underdetermination (a : Law × Param) {x y : State} (hxy : x ≠ y) :
    ¬ EntailsInput D {a} (fun c => c.boundary = x) ∧
      trajectory D ⟨a.1, a.2, x⟩ ≠ trajectory D ⟨a.1, a.2, y⟩ := by
  constructor
  · exact fun h => hxy ((entailsInput_iff D _ _).1 h ⟨a.1, a.2, y⟩ rfl).symm
  · exact fun h => hxy (congrFun h 0)

end Evolution

noncomputable section

inductive ResponseLaw
  | linear | quadratic
  deriving DecidableEq

def response : Dynamics ResponseLaw ℝ ℝ
  | .linear, θ, x => θ * x
  | .quadratic, θ, x => θ * x + x ^ 2

/-- A linear and a quadratic response agree forever at the boundary one.
Moving the initial state to two distinguishes the two calibrated laws in one step. -/
theorem indistinguishable_history :
    let a : InitialProblem ResponseLaw ℝ ℝ := ⟨.linear, 1, 1⟩
    let b : InitialProblem ResponseLaw ℝ ℝ := ⟨.quadratic, 0, 1⟩
    trajectory response a = trajectory response b ∧
      response a.law a.parameter 2 ≠ response b.law b.parameter 2 := by
  intro a b
  have ha : Solves response a (fun _ => 1) := ⟨rfl, fun _ => by norm_num [a, response]⟩
  have hb : Solves response b (fun _ => 1) := ⟨rfl, fun _ => by norm_num [b, response]⟩
  exact ⟨((solves_iff _ _ _).1 ha).symm.trans ((solves_iff _ _ _).1 hb),
    by norm_num [a, b, response]⟩

/-- Access to every time coordinate still permits a collision of settings. -/
theorem no_universal_history_readout :
    ¬ ∃ readout : range (trajectory response) → ResponseLaw × ℝ, ∀ c,
      readout (rangeFactorization (trajectory response) c) = c.setting := by
  apply no_readout_of_collision indistinguishable_history.1
  intro h
  exact ResponseLaw.noConfusion (congrArg Prod.fst h)

section Stability

/-- In the linear response model a viable regime damps every initial perturbation. -/
def LifePermitting (θ : ℝ) : Prop :=
  ∀ x : ℝ, Tendsto (trajectory response ⟨.linear, θ, x⟩) atTop (𝓝 0)

theorem linear_trajectory (θ x : ℝ) (n : ℕ) :
    trajectory response ⟨.linear, θ, x⟩ n = θ ^ n * x := by
  induction n with
  | zero => simp [trajectory]
  | succ n ih =>
    rw [trajectory, response, ih, pow_succ']
    ring

/-- The unit perturbation tests necessity, while the power law gives sufficiency
for every perturbation, including negative ones. -/
theorem lifePermitting_iff (θ : ℝ) : LifePermitting θ ↔ θ ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_Ioo, ← abs_lt]
  constructor
  · intro h
    simpa [funext (linear_trajectory θ 1)] using h 1
  · intro h x
    simpa [funext (linear_trajectory θ x)] using (tendsto_pow_atTop_nhds_zero_iff.mpr h).mul_const x

/-- A closed uncertainty band around a nominal parameter fits strictly inside
the stability window exactly up to its distance from the nearest endpoint. -/
theorem perturbation_tolerance (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∀ δ : ℝ, |δ| ≤ r → LifePermitting (θ + δ)) ↔ |θ| + r < 1 := by
  rw [← lt_sub_iff_add_lt, abs_lt]
  constructor
  · intro h
    have lower := ((lifePermitting_iff _).1 (h (-r) (by simp [abs_of_nonneg hr]))).1
    have upper := ((lifePermitting_iff _).1 (h r (by simp [abs_of_nonneg hr]))).2
    constructor <;> linarith
  · rintro ⟨lower, upper⟩ δ hδ
    obtain ⟨hl, hu⟩ := abs_le.mp hδ
    apply (lifePermitting_iff _).2
    constructor <;> linarith

/-- A zero boundary can conceal instability, even at both marginal parameter values. -/
theorem zero_boundary_masks_instability :
    (∀ θ : ℝ, Tendsto (trajectory response ⟨.linear, θ, 0⟩) atTop (𝓝 0)) ∧
      ¬ LifePermitting 1 ∧ ¬ LifePermitting (-1) := by
  refine ⟨fun θ => ?_, ?_, ?_⟩
  · simpa only [funext (linear_trajectory θ 0), mul_zero] using (tendsto_const_nhds (x := (0 : ℝ))
      (f := (atTop : Filter ℕ)))
  · norm_num [lifePermitting_iff]
  · norm_num [lifePermitting_iff]

def stabilityWindow : Set ℝ := {θ | LifePermitting θ}

private theorem window_eq : stabilityWindow = Ioo (-1 : ℝ) 1 :=
  Set.ext lifePermitting_iff

/-- Both calibrations range over exactly the same coefficients on the seed
interval. The inverse seed for the quadratic calibration uses the positive root. -/
theorem calibration_images :
    (fun s : ℝ => 100 * s) '' Ioc 0 1 = Ioc 0 100 ∧
      (fun s : ℝ => 100 * s ^ 2) '' Ioc 0 1 = Ioc 0 100 := by
  constructor <;> ext x <;> constructor
  · rintro ⟨s, ⟨hs, hu⟩, rfl⟩
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  · rintro ⟨hl, hu⟩
    exact ⟨x / 100, ⟨by linarith, by linarith⟩, by dsimp; ring⟩
  · rintro ⟨s, ⟨hs, hu⟩, rfl⟩
    exact ⟨by dsimp; positivity, by dsimp; nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hu)]⟩
  · rintro ⟨hl, hu⟩
    have hpos : 0 < x / 100 := by linarith
    refine ⟨Real.sqrt (x / 100), ⟨Real.sqrt_pos.2 hpos, Real.sqrt_le_one.2 (by linarith)⟩, ?_⟩
    dsimp
    rw [Real.sq_sqrt hpos.le]
    ring

/-- Two increasing calibrations cover the same interval of coefficients on
the unit seed interval. Their stability probabilities are one percent and ten percent. -/
theorem continuous_prior_sensitivity :
    (uniformParameter.map (fun s : ℝ => 100 * s)).real stabilityWindow = 1 / 100 ∧
      (uniformParameter.map (fun s : ℝ => 100 * s ^ 2)).real stabilityWindow = 1 / 10 := by
  have linear : (fun s : ℝ => 100 * s) ⁻¹' Ioo (-1) 1 ∩ Ioc 0 1 = Ioo 0 (1 / 100) := by
    ext s
    change (-1 < 100 * s ∧ 100 * s < 1) ∧ 0 < s ∧ s ≤ 1 ↔ 0 < s ∧ s < 1 / 100
    constructor
    · rintro ⟨⟨_, hu⟩, hl, _⟩
      exact ⟨hl, by linarith⟩
    · rintro ⟨hl, hu⟩
      exact ⟨⟨by linarith, by linarith⟩, hl, by linarith⟩
  have square : (fun s : ℝ => 100 * s ^ 2) ⁻¹' Ioo (-1) 1 ∩ Ioc 0 1 = Ioo 0 (1 / 10) := by
    ext s
    change (-1 < 100 * s ^ 2 ∧ 100 * s ^ 2 < 1) ∧ 0 < s ∧ s ≤ 1 ↔ 0 < s ∧ s < 1 / 10
    constructor
    · rintro ⟨⟨_, h⟩, h₀, _⟩
      refine ⟨h₀, ?_⟩
      by_contra! hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ s + 1 / 10 by linarith)]
    · rintro ⟨h₀, h⟩
      refine ⟨⟨by nlinarith [sq_nonneg s], ?_⟩, h₀, by linarith⟩
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1 / 10 + s by linarith)]
  rw [window_eq,
    map_measureReal_apply (by fun_prop) measurableSet_Ioo,
    map_measureReal_apply (by fun_prop) measurableSet_Ioo, uniformParameter,
    measureReal_restrict_apply' measurableSet_Ioc, measureReal_restrict_apply' measurableSet_Ioc,
    linear, square]
  norm_num [Real.volume_real_Ioo]

end Stability

section Ensembles

variable {Seed Output : Type*} [MeasurableSpace Seed] [MeasurableSpace Output]

/-- An output may itself encode a complete law, parameter and boundary state. -/
structure Ensemble (Seed Output : Type*) [MeasurableSpace Seed] [MeasurableSpace Output] where
  generate : Seed → Output
  measurable : Measurable generate
  prior : Measure Seed
  normalized : IsProbabilityMeasure prior

attribute [instance] Ensemble.normalized

def Ensemble.outputLaw (E : Ensemble Seed Output) : Measure Output := E.prior.map E.generate

instance (E : Ensemble Seed Output) : IsProbabilityMeasure E.outputLaw :=
  Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable |>.2 E.normalized

/-- Replacing the prior by a two-point mixture realizes any nominated probability
while retaining the very same generator. Both seeds can have positive mass. -/
theorem generator_window_spectrum (G : Seed → Output) (hG : Measurable G)
    {W : Set Output} (hW : MeasurableSet W) {i o : Seed} (hi : G i ∈ W) (ho : G o ∉ W)
    (p : unitInterval) :
    ∃ E : Ensemble Seed Output, E.generate = G ∧ E.outputLaw.real W = p.val := by
  let E : Ensemble Seed Output := ⟨G, hG, bernoulliMeasure i o p, inferInstance⟩
  refine ⟨E, rfl, ?_⟩
  rw [Ensemble.outputLaw, map_measureReal_apply E.measurable hW]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p (hG hW) hi ho

/-- Independent repetitions sample the seed prior. The report records whether
some generated output falls in the target. -/
def Ensemble.hitMass (E : Ensemble Seed Output) (W : Set Output) (n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin n => E.prior).real {s | ∃ j, E.generate (s j) ∈ W}

theorem hitMass_eq (E : Ensemble Seed Output) {W : Set Output} (hW : MeasurableSet W) (n : ℕ) :
    E.hitMass W n = 1 - (1 - E.outputLaw.real W) ^ n := by
  let misses := (E.generate ⁻¹' W)ᶜ
  have hm : MeasurableSet misses := (E.measurable hW).compl
  have event : {s : Fin n → Seed | ∃ j, E.generate (s j) ∈ W} =
      (univ.pi (fun _ => misses))ᶜ := by
    ext s
    simp [Set.mem_pi, misses]
  rw [Ensemble.hitMass, event, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => hm)]
  congr 1
  rw [Ensemble.outputLaw, map_measureReal_apply E.measurable hW,
    ← probReal_compl_eq_one_sub (E.measurable hW)]
  simp [measureReal_def, Measure.pi_pi, misses]

/-- Unlimited independent trials approach certainty of a hit exactly when the
selected generator and prior assign positive probability to a single hit. -/
theorem hitMass_tendsto_one_iff (E : Ensemble Seed Output) {W : Set Output} (hW : MeasurableSet W) :
    Tendsto (E.hitMass W) atTop (𝓝 1) ↔ 0 < E.outputLaw.real W := by
  simp_rw [funext (hitMass_eq E hW)]
  have h₁ : E.outputLaw.real W ≤ 1 := measureReal_le_one
  constructor
  · intro h
    have hpow := tendsto_const_nhds.sub h (a := (1 : ℝ))
    have habs : |1 - E.outputLaw.real W| < 1 := by simpa using hpow
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at habs
    linarith
  · intro hp
    have habs : |1 - E.outputLaw.real W| < 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_atTop_nhds_zero_iff.mpr habs)

/-- Worlds in this frame agree on the complete output distribution. An entity
is a generating specification and exists at a world when it is the one in use.
The empty sustaining relation models the bare statistical premises. -/
def outputFiberFrame (E : Ensemble Seed Output) :
    GroundingFrame {F : Ensemble Seed Output // F.outputLaw = E.outputLaw} (Ensemble Seed Output) where
  actual := ⟨E, rfl⟩
  existsAt w F := w.val = F
  sustains _ _ := False

/-- A distinct mechanism in the same output fiber makes the actual mechanism
modally contingent, even given all output probabilities. Supplying a sustaining
explanation would require an additional premise in this frame. -/
theorem multiverse_uplift {E F : Ensemble Seed Output} (hsame : F.outputLaw = E.outputLaw)
    (hdiff : F ≠ E) :
    contingentAt (KripkeFrame.universal _) (outputFiberFrame E) (outputFiberFrame E).actual E ∧
      ¬ GroundingAdequacy (outputFiberFrame E) := by
  have hc : Contingent (outputFiberFrame E) E := ⟨rfl, ⟨F, hsame⟩, hdiff⟩
  refine ⟨(contingent_iff_universal_contingentAt _ _).1 hc, fun h => ?_⟩
  obtain ⟨_, hg⟩ := h.explains E hc
  exact hg

/-- A hidden seed coordinate can carry different priors while the physical output
varies nontrivially. The generator reports a stable or unstable coefficient. -/
def hiddenSeed (tag : Bool) (p : unitInterval) : Ensemble (Bool × Bool) ℝ where
  generate s := if s.1 then 0 else 2
  measurable := Measurable.of_discrete
  prior := bernoulliMeasure (true, tag) (false, tag) p
  normalized := inferInstance

/-- The two priors put unit mass on disjoint seed events. They induce identical
laws on physical coefficients and identical search probabilities at every horizon. -/
theorem hidden_seed_countermodel (p : unitInterval) :
    (hiddenSeed true p).prior ≠ (hiddenSeed false p).prior ∧
      (hiddenSeed true p).outputLaw = (hiddenSeed false p).outputLaw ∧
      ∀ tag n, (hiddenSeed tag p).hitMass stabilityWindow n = 1 - (1 - p.val) ^ n := by
  have kernel (tag : Bool) :
      (hiddenSeed tag p).outputLaw = bernoulliMeasure (0 : ℝ) 2 p := by
    simp [Ensemble.outputLaw, hiddenSeed]
  refine ⟨?_, (kernel true).trans (kernel false).symm, ?_⟩
  · let A : Set (Bool × Bool) := {s | s.2 = true}
    have ht : (hiddenSeed true p).prior.real A = 1 :=
      bernoulliMeasure_real_apply_of_mem_of_mem p MeasurableSet.of_discrete rfl rfl
    have hf : (hiddenSeed false p).prior.real A = 0 :=
      bernoulliMeasure_real_apply_of_notMem_of_notMem p MeasurableSet.of_discrete
        Bool.noConfusion Bool.noConfusion
    intro h
    rw [h, hf] at ht
    exact zero_ne_one ht
  · intro tag n
    rw [window_eq, hitMass_eq _ measurableSet_Ioo, kernel,
      bernoulliMeasure_real_apply_of_mem_of_notMem p measurableSet_Ioo (by constructor <;> norm_num)
        (by simp)]

/-- This generator permits a third response coefficient. Its normalized prior
places both atoms on the slice where the extra output is absent. -/
def extraOutcome (p : unitInterval) : Ensemble (Bool × Bool) ℝ :=
  { hiddenSeed false p with
    generate := fun s => if s.2 then 3 else if s.1 then 0 else 2
    measurable := Measurable.of_discrete }

/-- Even the range of a generator can vary at fixed output law. Here no
bijection of seeds accounts for the difference, since only one range contains
the coefficient 3. The chosen specification is contingent among complete output-law matches. -/
theorem physical_ensemble_countermodel (p : unitInterval) :
    let E := hiddenSeed true p
    let F := extraOutcome p
    (3 : ℝ) ∈ range F.generate ∧ (3 : ℝ) ∉ range E.generate ∧ E.prior ≠ F.prior ∧
      F.outputLaw = E.outputLaw ∧
      contingentAt (KripkeFrame.universal _) (outputFiberFrame E) (outputFiberFrame E).actual E ∧
      ¬ GroundingAdequacy (outputFiberFrame E) := by
  intro E F
  have priors : E.prior ≠ F.prior := (hidden_seed_countermodel p).1
  have laws : F.outputLaw = E.outputLaw := by
    simp [E, F, Ensemble.outputLaw, extraOutcome, hiddenSeed]
  refine ⟨⟨(true, true), rfl⟩, ?_, priors, laws,
    multiverse_uplift laws (fun h => priors (congrArg Ensemble.prior h.symm))⟩
  rintro ⟨⟨b, tag⟩, hb⟩
  cases b <;> norm_num [E, hiddenSeed] at hb

end Ensembles

end

end DDF.Physics.PhysicalLawContingencyAndFineTuning
