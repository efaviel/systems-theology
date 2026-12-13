import DDF.Interop.CausalDoCalculusAndIdentifiability
import Mathlib

/-!
# Association, prediction, and intervention in finite causal models

Covariance measures the observational association of two binary indicators. Accuracy
measures agreement with a specified prediction rule. A causal risk evaluates an
outcome after replacing one structural equation and retaining the same exogenous law.
All three quantities below are probabilities or functions of probabilities of SCM runs.
-/

namespace DDF.Epistemics.CausalExplanationVsCorrelationAndPrediction

open DDF.Interop.CausalDoCalculusAndIdentifiability
open DDF.Foundations.CausalGraphsAndProvenance (RankedDAG)
open scoped BigOperators

noncomputable section

section Statistics

variable {V Ω : Type*} [Fintype V] [Fintype Ω] (M : SCM V Bool Ω)

/-- Probability that a binary variable takes value one. -/
def prevalence (v : V) : ℝ := M.event (fun s => s v = true)

/-- For indicators, the product is the indicator of joint success. -/
def covariance (x y : V) : ℝ :=
  M.event (fun s => s x = true ∧ s y = true) - prevalence M x * prevalence M y

/-- Observational risk in the selected group. We use its ratio only on supported groups. -/
def observedRisk (x y : V) (b : Bool) : ℝ :=
  M.event (fun s => s x = b ∧ s y = true) / M.event (fun s => s x = b)

/-- Risk after fixing a variable by surgery. -/
def causalRisk (x y : V) (b : Bool) : ℝ := prevalence (M.doAt x b) y

/-- The rule reads the specified feature. The response is scored in the same run. -/
def accuracy (feature target : V) (predict : Bool → Bool) : ℝ :=
  M.event (fun s => predict (s feature) = s target)

/-- On supported groups the observational risk difference controls the sign of covariance.
The scaling factor is exactly the variance of the exposure indicator. -/
theorem covariance_eq_risk_contrast (x y : V)
    (hp : 0 < prevalence M x) (hq : prevalence M x < 1) :
    covariance M x y = prevalence M x * (1 - prevalence M x) *
      (observedRisk M x y true - observedRisk M x y false) := by
  let mass (b : Bool) := M.event (fun s => s x = b)
  let joint (b : Bool) := M.event (fun s => s x = b ∧ s y = true)
  have total : M.event (fun _ => True) = 1 := by
    simp [SCM.event, FiniteLaw.prob, M.noise.total]
  have splitMass : mass false + mass true = 1 := by
    rw [← total, M.event_partition (fun s => s x) (fun _ => True)]
    simp [mass, add_comm]
  have splitY : prevalence M y = joint false + joint true := by
    simpa only [prevalence, joint, Fintype.sum_bool, add_comm] using
      M.event_partition (fun s => s x) (fun s => s y = true)
  change 0 < mass true at hp
  change mass true < 1 at hq
  have hfalse : mass false ≠ 0 := by linarith
  change joint true - mass true * prevalence M y =
    mass true * (1 - mass true) * (joint true / mass true - joint false / mass false)
  rw [splitY, show 1 - mass true = mass false by linarith]
  field_simp [hp.ne', hfalse]
  linear_combination (-joint true) * splitMass

/-- No pair of binary indicators can have covariance exceeding one quarter. -/
theorem covariance_le_quarter (x y : V) : covariance M x y ≤ 1 / 4 := by
  let joint := M.event (fun s => s x = true ∧ s y = true)
  have hx : joint ≤ prevalence M x := M.noise.prob_mono fun _ h => h.1
  have hy : joint ≤ prevalence M y := M.noise.prob_mono fun _ h => h.2
  have px : 0 ≤ prevalence M x := M.noise.prob_nonneg _
  have py : 0 ≤ prevalence M y := M.noise.prob_nonneg _
  change joint - prevalence M x * prevalence M y ≤ 1 / 4
  rcases le_total (prevalence M x) (prevalence M y) with h | h
  · nlinarith [mul_nonneg px (sub_nonneg.mpr h), sq_nonneg (prevalence M x - 1 / 2)]
  · nlinarith [mul_nonneg py (sub_nonneg.mpr h), sq_nonneg (prevalence M y - 1 / 2)]

/-- Consistency protects every correct prediction on a unit already at the fixed
setting. Consequently the loss in accuracy is at most the mass outside that setting. -/
theorem accuracy_transport_bound (feature target setting : V) (f : Bool → Bool) (b : Bool) :
    accuracy M feature target f + M.event (fun s => s setting = b) ≤
      1 + accuracy (M.doAt setting b) feature target f := by
  classical
  let correct (s : V → Bool) := f (s feature) = s target
  change M.noise.prob (fun w => correct (M.run w)) +
    M.noise.prob (fun w => M.run w setting = b) ≤
    1 + M.noise.prob (fun w => correct ((M.doAt setting b).run w))
  unfold FiniteLaw.prob
  rw [← M.noise.total, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  by_cases h : M.run w setting = b
  · have same : correct ((M.doAt setting b).run w) ↔ correct (M.run w) := by
      rw [M.consistency w h]
    by_cases ho : correct (M.run w)
    · simp [h, ho, same.mpr ho]
    · have hi : ¬ correct ((M.doAt setting b).run w) := fun hc => ho (same.mp hc)
      simp [h, ho, hi]
  · have hn := M.noise.nonneg w
    by_cases ho : correct (M.run w) <;> by_cases hi : correct ((M.doAt setting b).run w) <;>
      simp [h, ho, hi, hn]

end Statistics

/-- Symmetric Bernoulli noise shared by the finite witnesses. -/
def fair : FiniteLaw Bool := Examples.coin (1 / 2) (by constructor <;> norm_num)

private theorem coin_mass (p : ℝ) (hp : p ∈ Set.Icc 0 1) (b : Bool) :
    (Examples.coin p hp).prob (fun u => u = b) = if b then p else 1 - p := by
  cases b <;> simp [FiniteLaw.prob, Examples.coin]

section CommonCause

/-- The two leaves have one common parent and no outgoing edges. -/
def forkGraph : RankedDAG Site where
  edges
    | .first, .second | .first, .outcome => True
    | _, _ => False
  rank
    | .first => 0
    | _ => 1
  rank_lt p i h := by cases p <;> cases i <;> first | contradiction | decide

/-- Both leaves copy the common cause. Only the root draws noise. -/
def commonCause (μ : FiniteLaw Bool) : SCM Site Bool Bool where
  graph := forkGraph
  noise := μ
  rule u
    | .first => fun _ => u
    | .second => fun parents => parents ⟨.first, trivial⟩
    | .outcome => fun parents => parents ⟨.first, trivial⟩

private theorem fork_run (μ : FiniteLaw Bool) (u : Bool) :
    (commonCause μ).run u = fun _ => u := by
  apply SCM.run_eq_solution
  intro i
  cases i <;> rfl

private theorem fork_do_run (μ : FiniteLaw Bool) (b u : Bool) :
    ((commonCause μ).doAt .second b).run u = OrderedModel.values u b u := by
  refine SCM.run_do_eq_solution _ _ _ _ _ rfl ?_
  intro i hi
  cases i with
  | first | outcome => rfl
  | second => exact (hi rfl).elim

/-- For every common-cause law the covariance is the variance of the root. Surgery on
a leaf leaves the entire binary outcome law invariant, even on individual noise states. -/
theorem commonCause_laws (μ : FiniteLaw Bool) :
    covariance (commonCause μ) .second .outcome =
      μ.prob (· = true) * (1 - μ.prob (· = true)) ∧
    ∀ b y, ((commonCause μ).doAt .second b).event (fun s => s .outcome = y) =
      μ.prob (· = y) := by
  constructor
  · simp only [covariance, prevalence, SCM.event, fork_run, and_self]
    change μ.prob (· = true) - μ.prob (· = true) * μ.prob (· = true) = _
    ring
  · intro b y
    simp only [SCM.event, fork_do_run]
    rfl

/-- The fair fork attains the global upper bound on covariance with zero causal effect. -/
theorem maximal_covariance_zero_effect :
    covariance (commonCause fair) .second .outcome = 1 / 4 ∧
    0 < covariance (commonCause fair) .second .outcome ∧
    causalRisk (commonCause fair) .second .outcome true =
      causalRisk (commonCause fair) .second .outcome false := by
  obtain ⟨cov, risks⟩ := commonCause_laws fair
  simp only [cov, causalRisk, prevalence, risks]
  norm_num [fair, coin_mass]

/-- A leaf perfectly diagnoses its parent until the reading itself is fixed.
Accuracy then equals the prior mass of the reported label. -/
theorem intervening_on_downstream_predictor (p : ℝ) (hp : p ∈ Set.Icc 0 1) (b : Bool) :
    let M := commonCause (Examples.coin p hp)
    accuracy M .second .first id = 1 ∧
      accuracy (M.doAt .second b) .second .first id = if b then p else 1 - p := by
  dsimp only
  simp only [accuracy, SCM.event, fork_run, fork_do_run]
  constructor
  · change (Examples.coin p hp).prob (fun u => u = u) = 1
    simpa [FiniteLaw.prob] using (Examples.coin p hp).total
  · change (Examples.coin p hp).prob (fun u => b = u) = _
    simpa only [eq_comm (a := b)] using coin_mass p hp b

end CommonCause

section Reversal

open Examples (simpson)

/-- Although assignment depends on prognosis, symmetry balances the pooled arms. -/
theorem reversal_treatment_mass : prevalence simpson.scm .second = 1 / 2 := by
  unfold prevalence SCM.event
  simp only [OrderedModel.observational_run]
  change (simpson.upstream.prod simpson.residual).prob
    (fun w => simpson.assign (simpson.baseline w.1) w.1 = true) = _
  rw [simpson.upstream.first_marginal simpson.residual
    (fun u => simpson.assign (simpson.baseline u) u = true)]
  change ((Examples.coin (1 / 2) _).prod (Examples.coin (3 / 4) _)).prob
    (fun u => (if u.2 then !u.1 else u.1) = true) = _
  norm_num [FiniteLaw.prob, FiniteLaw.prod, Examples.coin, Fintype.sum_prod_type,
    Fintype.sum_bool]

/-- The crude risk falls by one eighth. The intervention raises risk by one quarter.
All four exposure-by-prognosis cells have support in this witness. -/
theorem negative_covariance_positive_effect :
    covariance simpson.scm .second .outcome = -(1 / 32) ∧
    covariance simpson.scm .second .outcome < 0 ∧
    causalRisk simpson.scm .second .outcome false <
      causalRisk simpson.scm .second .outcome true ∧
    causalRisk simpson.scm .second .outcome true -
      causalRisk simpson.scm .second .outcome false = 1 / 4 ∧
    ∀ b, simpson.Overlap b := by
  obtain ⟨obs₁, obs₀, do₁, do₀⟩ := Examples.simpson_rates
  have obs (b : Bool) : observedRisk simpson.scm .second .outcome b =
      simpson.crude b true := (simpson.crude_eq_event_ratio b true).symm
  have cov := covariance_eq_risk_contrast simpson.scm .second .outcome
    (by rw [reversal_treatment_mass]; norm_num) (by rw [reversal_treatment_mass]; norm_num)
  rw [reversal_treatment_mass, obs, obs, obs₁, obs₀] at cov
  change _ ∧ _ ∧ simpson.doRisk false true < simpson.doRisk true true ∧
    simpson.doRisk true true - simpson.doRisk false true = _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, Examples.simpson_overlap⟩ <;> norm_num [cov, do₀, do₁]

end Reversal

section DownstreamPrediction

/-- A label and a setting both feed a measurement. Neither is a child of the other. -/
def measurementGraph : RankedDAG Site where
  edges
    | .first, .outcome | .second, .outcome => True
    | _, _ => False
  rank
    | .outcome => 1
    | _ => 0
  rank_lt p i h := by cases p <;> cases i <;> first | contradiction | decide

/-- The sensor reports the label in its calibrated setting and inverts it otherwise. -/
def readSensor (calibration setting label : Bool) : Bool :=
  if setting = calibration then label else !label

/-- The first noise bit is the natural setting. The independent fair bit is the label.
The observational setting equation matches the sensor calibration on every unit. -/
def sensor (μ : FiniteLaw Bool) : SCM Site Bool (Bool × Bool) where
  graph := measurementGraph
  noise := μ.prod fair
  rule w
    | .first => fun _ => w.2
    | .second => fun _ => w.1
    | .outcome => fun parents =>
        readSensor w.1 (parents ⟨.second, trivial⟩) (parents ⟨.first, trivial⟩)

private theorem sensor_run (μ : FiniteLaw Bool) (w : Bool × Bool) :
    (sensor μ).run w = OrderedModel.values w.2 w.1 w.2 := by
  apply SCM.run_eq_solution
  intro i
  cases i with
  | first | second => rfl
  | outcome => exact ite_eq_left rfl

private theorem sensor_do_run (μ : FiniteLaw Bool) (b : Bool) (w : Bool × Bool) :
    ((sensor μ).doAt .second b).run w =
      OrderedModel.values w.2 b (readSensor w.1 b w.2) := by
  refine SCM.run_do_eq_solution _ _ _ _ _ rfl ?_
  intro i hi
  cases i with
  | first | outcome => rfl
  | second => exact (hi rfl).elim

/-- The downstream reading always predicts the upstream label on natural runs.
After fixing the setting, exactly the units calibrated to that value are correct. -/
theorem sensor_accuracies (μ : FiniteLaw Bool) (b : Bool) :
    accuracy (sensor μ) .outcome .first id = 1 ∧
    accuracy ((sensor μ).doAt .second b) .outcome .first id = μ.prob (· = b) ∧
    (sensor μ).event (fun s => s .second = b) = μ.prob (· = b) := by
  constructor
  · simp only [accuracy, SCM.event, sensor_run]
    change (μ.prod fair).prob (fun w => w.2 = w.2) = 1
    simp [FiniteLaw.prob, (μ.prod fair).total]
  constructor
  · simp only [accuracy, SCM.event, sensor_do_run]
    change (μ.prod fair).prob (fun w => readSensor w.1 b w.2 = w.2) = _
    rw [← μ.first_marginal fair (· = b)]
    apply FiniteLaw.prob_congr
    rintro ⟨u, y⟩
    cases u <;> cases b <;> cases y <;> decide
  · simp only [SCM.event, sensor_run]
    exact μ.first_marginal fair (· = b)

/-- The target remains balanced after either intervention, for every calibration law. -/
theorem sensor_balanced_target (μ : FiniteLaw Bool) (b : Bool) :
    prevalence (sensor μ) .first = 1 / 2 ∧ causalRisk (sensor μ) .second .first b = 1 / 2 := by
  have marginal : (μ.prod fair).prob (fun w => w.2 = true) = 1 / 2 := by
    have rectangle := μ.rectangle fair (fun _ => True) (· = true)
    have total : μ.prob (fun _ => True) = 1 := by simpa [FiniteLaw.prob] using μ.total
    simpa [total, fair, coin_mass] using rectangle
  simp only [causalRisk, prevalence, SCM.event, sensor_run, sensor_do_run]
  exact ⟨marginal, marginal⟩

/-- A balanced target and a balanced downstream reading agree on every observation.
Forcing the other setting reverses the reading on every unit. -/
theorem perfect_prediction_zero_interventional_accuracy :
    ∃ M : SCM Site Bool (Bool × Bool),
      prevalence M .first = 1 / 2 ∧ causalRisk M .second .first true = 1 / 2 ∧
      accuracy M .outcome .first id = 1 ∧ accuracy (M.doAt .second true) .outcome .first id = 0 := by
  let μ := Examples.coin 0 (by constructor <;> norm_num)
  obtain ⟨obs, fixed, _⟩ := sensor_accuracies μ true
  obtain ⟨label, fixedLabel⟩ := sensor_balanced_target μ true
  exact ⟨sensor μ, label, fixedLabel, obs, by simpa [μ, coin_mass] using fixed⟩

/-- With both settings observed, post-intervention accuracy can still be smaller than
any prescribed positive tolerance. The chosen intervention has positive probability. -/
theorem supported_prediction_collapse {ε : ℝ} (hε : 0 < ε) :
    ∃ M : SCM Site Bool (Bool × Bool),
      (∀ b, 0 < M.event (fun s => s .second = b)) ∧
      accuracy M .outcome .first id = 1 ∧
      0 < accuracy (M.doAt .second true) .outcome .first id ∧
      accuracy (M.doAt .second true) .outcome .first id < ε := by
  let p := min (ε / 2) (1 / 2)
  have hp : 0 < p := lt_min (half_pos hε) (by norm_num)
  have hsmall : p < ε := (min_le_left ..).trans_lt (half_lt_self hε)
  have hunit : p < 1 := (min_le_right ..).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  let μ := Examples.coin p ⟨hp.le, hunit.le⟩
  obtain ⟨obs, fixed, _⟩ := sensor_accuracies μ true
  have rate : accuracy ((sensor μ).doAt .second true) .outcome .first id = p := by
    simpa [μ, coin_mass] using fixed
  refine ⟨sensor μ, ?_, obs, rate ▸ hp, rate ▸ hsmall⟩
  intro b
  rw [(sensor_accuracies μ b).2.2]
  cases b <;> simp [μ, coin_mass, hp, hunit]

end DownstreamPrediction

open Lean in
run_cmd do
  let root := `DDF.Epistemics.CausalExplanationVsCorrelationAndPrediction
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let owned := (← getEnv).constants.map₂.toList.filter fun (name, _) =>
    root.isPrefixOf (privateToUserName name)
  unless owned.any (fun (name, _) => name == ``supported_prediction_collapse) do
    throwError "Missing prediction theorem in dependency check"
  for (name, _) in owned do
    let extra := (← collectAxioms name).filter fun dep => !allowed.contains dep
    unless extra.isEmpty do throwError "{name} depends on {extra}"

end

end DDF.Epistemics.CausalExplanationVsCorrelationAndPrediction
