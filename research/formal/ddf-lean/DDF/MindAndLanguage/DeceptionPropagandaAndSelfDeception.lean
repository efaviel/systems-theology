import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Reality.TruthEncounterAndEpistemicLight
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Testimony, precision, and selective evidence

A location report has a value and an assigned precision. Under the Gaussian model,
changing a report moves the center of its likelihood. Changing its precision changes
the curvature. A second model restricts the possible worlds to zero and one. In that
model each report contributes a signed log likelihood ratio, and a selective listener
can discount a report even while correctly identifying its sign.

All probabilities of deception below are the listener's credences. The actual world is
specified separately. Limits along repeated records describe those records. The
one-step expectation uses the prior predictive distribution of an explicit experiment.
-/

namespace DDF.MindAndLanguage.DeceptionPropagandaAndSelfDeception

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology ENNReal NNReal
open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Reality.TruthEncounterAndEpistemicLight (ObjectiveTruth)

noncomputable section

/-! ## Gaussian location reports -/

/-- Exponential quadratic factor. A nonnegative coefficient represents precision. -/
def kernel (precision report world : ℝ) : ℝ :=
  exp (-(precision * (world - report) ^ 2) / 2)

/-- Algebraic weighted center. Its Gaussian interpretation uses proper precisions. -/
def center (s m x y : ℝ) : ℝ := (s * x + m * y) / (s + m)

/-- Completing the square identifies the entire posterior shape. -/
theorem gaussian_fusion {s m : ℝ} (h : 0 < s + m) (x y z : ℝ) :
    kernel s x z * kernel m y z =
      exp (-(s * m * (x - y) ^ 2) / (2 * (s + m))) *
        kernel (s + m) (center s m x y) z := by
  unfold kernel center
  rw [← exp_add, ← exp_add]
  congr 1
  field_simp [h.ne']
  ring

/-- At fixed precision, an ordinary falsification of the external value has a fixed gain. -/
theorem lie_displacement {s m : ℝ} (h : 0 < s + m) (x honest lie : ℝ) :
    center s m x lie - center s m x honest = m / (s + m) * (lie - honest) := by
  unfold center
  field_simp [h.ne']
  ring

/-- A truthful report's residual influence is exactly its share of total precision. -/
theorem center_relative_to_report {s m : ℝ} (h : 0 < s + m) (x y : ℝ) :
    center s m x y = y + s / (s + m) * (x - y) := by
  unfold center
  field_simp [h.ne']
  ring

/-- A bounded convergent self-precision cannot offset unbounded assigned report precision.
The endpoint `a = 0` describes the simultaneous erosion and inflation attack. -/
theorem center_capture {s m : ℕ → ℝ} {a : ℝ} (hs : Tendsto s atTop (𝓝 a))
    (hm : Tendsto m atTop atTop) (x y : ℝ) :
    Tendsto (fun n => center (s n) (m n) x y) atTop (𝓝 y) := by
  have hsum := hs.add_atTop hm
  have hr := (hs.div_atTop hsum).mul_const (x - y)
  have hc := hr.const_add y
  simp only [zero_mul, add_zero] at hc
  apply hc.congr'
  filter_upwards [hsum.eventually_gt_atTop 0] with n hn
  exact (center_relative_to_report hn x y).symm

/-- Either observation can carry zero precision if the other carries positive precision. -/
structure LocationPrecisions where
  direct : ℝ≥0
  report : ℝ≥0
  total_pos : 0 < direct + report

/-- With proper precisions the estimate lies between the two observations in either order. -/
theorem center_mem_observation_interval (p : LocationPrecisions) (x y : ℝ) :
    center p.direct p.report x y ∈ Set.Icc (min x y) (max x y) := by
  have ht : 0 < (p.direct : ℝ) + p.report := by exact_mod_cast p.total_pos
  rw [Set.mem_Icc, center, le_div_iff₀ ht, div_le_iff₀ ht]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left (min_le_left x y) p.direct.coe_nonneg,
      mul_le_mul_of_nonneg_left (min_le_right x y) p.report.coe_nonneg]
  · nlinarith only [mul_le_mul_of_nonneg_left (le_max_left x y) p.direct.coe_nonneg,
      mul_le_mul_of_nonneg_left (le_max_right x y) p.report.coe_nonneg]

/-- With both precisions zero the likelihood has infinite Lebesgue mass. -/
theorem zero_precision_likelihood_mass (x y : ℝ) :
    (∫⁻ z : ℝ, ENNReal.ofReal (kernel 0 x z * kernel 0 y z)) = ⊤ := by
  simp [kernel]

/-- The Gaussian law obtained by normalizing two reports with positive total precision. -/
def locationPosterior (p : LocationPrecisions) (x y : ℝ) : Measure ℝ :=
  gaussianReal (center p.direct p.report x y) (p.direct + p.report)⁻¹

instance (p : LocationPrecisions) (x y : ℝ) : IsProbabilityMeasure (locationPosterior p x y) := by
  unfold locationPosterior
  infer_instance

/-- The normalized Gaussian density is proportional to the original product of
likelihoods, with one positive constant valid simultaneously at all candidate worlds. -/
theorem posterior_density_proportional {s m : ℝ} (ht : 0 < s + m) (x y : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, gaussianPDFReal (center s m x y) ((s + m)⁻¹).toNNReal z =
      C * (kernel s x z * kernel m y z) := by
  let q := (sqrt (2 * π * (s + m)⁻¹))⁻¹
  let k := exp (-(s * m * (x - y) ^ 2) / (2 * (s + m)))
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨q / k, div_pos hq (exp_pos _), ?_⟩
  intro z
  rw [gaussian_fusion ht]
  change gaussianPDFReal _ _ z = q / k * (k * _)
  rw [← mul_assoc, div_mul_cancel₀ _ (exp_pos _).ne', gaussianPDFReal_def]
  simp only [Real.coe_toNNReal _ (inv_nonneg.mpr ht.le)]
  apply congrArg (q * ·)
  apply congrArg exp
  field_simp [ht.ne']

/-- One constant normalizes the original likelihood for every event under the posterior. -/
theorem locationPosterior_apply (p : LocationPrecisions) (x y : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Set ℝ, locationPosterior p x y A =
      ∫⁻ z in A, ENNReal.ofReal (C * (kernel p.direct x z * kernel p.report y z)) := by
  have ht : 0 < (p.direct : ℝ) + p.report := by exact_mod_cast p.total_pos
  obtain ⟨C, hC, density⟩ := posterior_density_proportional ht x y
  have hv : (((p.direct : ℝ) + p.report)⁻¹).toNNReal = (p.direct + p.report)⁻¹ := by
    ext
    simp [Real.coe_toNNReal _ (inv_nonneg.mpr ht.le)]
  rw [hv] at density
  refine ⟨C, hC, fun A => ?_⟩
  rw [locationPosterior, gaussianReal_apply _ (inv_ne_zero p.total_pos.ne')]
  simp only [gaussianPDF, density]

/-- Capture holds for the full distribution. Every fixed neighborhood of the false
report eventually has arbitrarily small probability outside it. -/
theorem posterior_concentration {p : ℕ → LocationPrecisions} {a : ℝ}
    (hs : Tendsto (fun n => ((p n).direct : ℝ)) atTop (𝓝 a))
    (hm : Tendsto (fun n => ((p n).report : ℝ)) atTop atTop) (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => locationPosterior (p n) x y {z | r ≤ |z - y|})
      atTop (𝓝 0) := by
  have hsum := hs.add_atTop hm
  have hc := Metric.tendsto_nhds.mp (center_capture hs hm x y) (r / 2) (half_pos hr)
  have hv := (tendsto_inv_atTop_zero.comp hsum).div_const ((r / 2) ^ 2)
  have hu := ENNReal.tendsto_ofReal hv
  simp only [zero_div, ENNReal.ofReal_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hc] with n hn
  let c := center (p n).direct (p n).report x y
  let v := ((p n).direct + (p n).report)⁻¹
  have hc' : |c - y| < r / 2 := by simpa [Real.dist_eq, c] using hn
  have tail := meas_ge_le_variance_div_sq (μ := gaussianReal c v)
    (memLp_id_gaussianReal' 2 (by norm_num)) (half_pos hr)
  simp only [variance_id_gaussianReal, id, integral_id_gaussianReal] at tail
  calc
    _ ≤ gaussianReal c v {z | r / 2 ≤ |z - c|} := by
      apply measure_mono
      intro z hz
      change r ≤ |z - y| at hz
      change r / 2 ≤ |z - c|
      have ht := abs_sub_le z c y
      linarith
    _ ≤ _ := by
      simpa [v] using tail

/-- Concrete schedules realize both precision limits with the direct observation
fixed at the actual world and the public assertion objectively false. -/
theorem truthful_perception_captured :
    ¬ ObjectiveTruth (0 : ℝ) {1} ∧
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop ∧
    ∀ r : ℝ, 0 < r →
      Tendsto (fun n : ℕ => locationPosterior ⟨1 / (n + 1), n + 1, by positivity⟩
        0 1 {z | r ≤ |z - 1|}) atTop (𝓝 0) := by
  have hm : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨by norm_num [ObjectiveTruth], tendsto_one_div_add_atTop_nhds_zero_nat, hm, ?_⟩
  intro r hr
  apply posterior_concentration (x := 0) (y := 1) (hr := hr)
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  · simpa using hm

/-! ## Selective Bayesian updating -/

/-- Prior predictive chance of a favorable report in a symmetric binary experiment.
When the favored world holds, the report has probability `sigmoid d`; in the other
world it has probability `sigmoid (-d)`. The prior log odds are `L`. -/
def predictive (L d : ℝ) : ℝ :=
  sigmoid L * sigmoid d + sigmoid (-L) * sigmoid (-d)

/-- Expected next credence with signed multipliers on the two log likelihoods.
A negative multiplier reverses the direction of that update. -/
def expectedNext (L d u v : ℝ) : ℝ :=
  predictive L d * sigmoid (L + u * d) + (1 - predictive L d) * sigmoid (L - v * d)

/-- A discount retains a fraction of each log likelihood, including zero and one. -/
def discountedExpectedNext (L d : ℝ) (u v : Set.Icc (0 : ℝ) 1) : ℝ :=
  expectedNext L d u v

/-- Each discounted branch stays between the prior and its fully calibrated update. -/
theorem discounted_branch_bounds (L : ℝ) {d : ℝ} (hd : 0 ≤ d) (u v : Set.Icc (0 : ℝ) 1) :
    sigmoid (L + u * d) ∈ Set.Icc (sigmoid L) (sigmoid (L + d)) ∧
    sigmoid (L - v * d) ∈ Set.Icc (sigmoid (L - d)) (sigmoid L) := by
  have bounds (t : Set.Icc (0 : ℝ) 1) : 0 ≤ (t : ℝ) * d ∧ (t : ℝ) * d ≤ d :=
    ⟨mul_nonneg t.property.1 hd, by simpa using mul_le_mul_of_nonneg_right t.property.2 hd⟩
  simp only [Set.mem_Icc, sigmoid_le_iff]
  obtain ⟨hu₀, hu₁⟩ := bounds u
  obtain ⟨hv₀, hv₁⟩ := bounds v
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem predictive_complement (L d : ℝ) :
    1 - predictive L d = predictive L (-d) := by
  simp only [predictive, neg_neg, sigmoid_neg]
  ring

/-- Multiplying the calibrated posterior by its predictive report probability
recovers the joint probability of the favored world and that report. -/
theorem predictive_times_posterior (L d : ℝ) :
    predictive L d * sigmoid (L + d) = sigmoid L * sigmoid d := by
  have hL := sigmoid_mul_rexp_neg L
  have hd := sigmoid_mul_rexp_neg d
  rw [predictive, ← hL, ← hd, sigmoid_def (L + d), neg_add, exp_add]
  have hpos : 0 < 1 + exp (-L) * exp (-d) := by positivity
  field_simp [hpos.ne']

/-- The binary one-step martingale identity holds at every history with prior log odds
`L` when both branches use their calibrated likelihood ratios. -/
theorem calibrated_neutrality (L d : ℝ) : expectedNext L d 1 1 = sigmoid L := by
  rw [expectedNext, one_mul, predictive_complement, sub_eq_add_neg,
    predictive_times_posterior, predictive_times_posterior, sigmoid_neg]
  ring

/-- At an even prior the martingale identity fails upwards exactly when favorable
evidence has greater weight. The underlying predictive law is held fixed. -/
theorem selective_drift_iff {d : ℝ} (hd : 0 < d) (u v : ℝ) :
    sigmoid 0 < expectedNext 0 d u v ↔ v < u := by
  have hp : predictive 0 d = 1 / 2 := by
    simp only [predictive, neg_zero, sigmoid_zero, sigmoid_neg]
    ring
  rw [expectedNext, hp, zero_add, zero_sub, sigmoid_neg, sigmoid_zero]
  constructor
  · intro h
    have h' : sigmoid (v * d) < sigmoid (u * d) := by linarith
    exact (mul_lt_mul_iff_left₀ hd).mp (sigmoid_lt_iff.mp h')
  · intro h
    have h' := sigmoid_strictMono (mul_lt_mul_of_pos_right h hd)
    linarith

/-- Greater corrective weight strictly lowers the forecast at every finite prior log odds. -/
theorem expectedNext_strictAnti_corrective (L u : ℝ) {d : ℝ} (hd : 0 < d) :
    StrictAnti (expectedNext L d u) := by
  intro v w hvw
  unfold expectedNext
  have hmass : 0 < 1 - predictive L d := by
    rw [predictive_complement, predictive]
    exact add_pos (mul_pos (sigmoid_pos _) (sigmoid_pos _)) (mul_pos (sigmoid_pos _) (sigmoid_pos _))
  have h := sub_lt_sub_left (mul_lt_mul_of_pos_right hvw hd) L
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sigmoid_strictMono h) hmass) _

/-- With all favorable evidence retained, strict upward bias occurs exactly when
the listener retains less than the full corrective report. -/
theorem discounted_corrections_bias_iff (L : ℝ) {d : ℝ} (hd : 0 < d) (v : Set.Icc (0 : ℝ) 1) :
    sigmoid L < discountedExpectedNext L d 1 v ↔ v < 1 := by
  change sigmoid L < expectedNext L d 1 v ↔ (v : ℝ) < 1
  rw [← calibrated_neutrality L d]
  exact (expectedNext_strictAnti_corrective L 1 hd).lt_iff_gt

/-- Signed-weight compatibility lemma. Its range includes reversal of corrective evidence. -/
theorem discount_corrections_biases_every_prior (L : ℝ) {d v : ℝ} (hd : 0 < d) (hv : v < 1) :
    sigmoid L < expectedNext L d 1 v := by
  rw [← calibrated_neutrality L d]
  exact expectedNext_strictAnti_corrective L 1 hd hv

/-! ## Keeping a record across rounds -/

/-- A round contains a favorable report at one and a truthful self-observation at
zero. Their effective precisions are `m` and `s`. A fresh corroborating report at
zero has precision `w`. The gain is in log odds of world one against world zero. -/
def gain (m s w : ℝ) : ℝ := (m - s - w) / 2

/-- One independent round has a public report at `y` and two corrective readings at `x`. -/
def roundLikelihood (m s w x y z : ℝ) : ℝ :=
  kernel m y z * kernel s x z * kernel w x z

/-- Evaluating the same observed round in each candidate world gives a log Bayes
factor proportional to the squared distance between those worlds. -/
theorem round_likelihood_ratio_at (m s w x y : ℝ) :
    roundLikelihood m s w x y y / roundLikelihood m s w x y x =
      exp ((y - x) ^ 2 * gain m s w) := by
  simp only [roundLikelihood, kernel, ← exp_add, ← exp_sub]
  congr 1
  unfold gain
  ring

/-- At unit separation the per-round log Bayes factor is exactly `gain` in either order. -/
theorem round_likelihood_ratio_unit_distance (m s w : ℝ) {x y : ℝ} (h : |y - x| = 1) :
    roundLikelihood m s w x y y / roundLikelihood m s w x y x = exp (gain m s w) := by
  rw [round_likelihood_ratio_at, ← sq_abs, h, one_pow, one_mul]

/-- The binary locations zero and one have unit separation. -/
theorem round_likelihood_ratio (m s w : ℝ) :
    (kernel m 1 1 * kernel s 0 1 * kernel w 0 1) /
      (kernel m 1 0 * kernel s 0 0 * kernel w 0 0) = exp (gain m s w) :=
  round_likelihood_ratio_unit_distance m s w (x := 0) (y := 1) (by norm_num)

/-- Iterating the observed Gaussian factor adds the distance-scaled evidence on every round. -/
theorem gaussian_record_log_odds (m s w x y L : ℝ) (n : ℕ) :
    log (PosteriorOdds (exp L) (List.replicate n
      (roundLikelihood m s w x y y / roundLikelihood m s w x y x))) =
      L + (n : ℝ) * ((y - x) ^ 2 * gain m s w) := by
  rw [round_likelihood_ratio_at]
  simp [PosteriorOdds, Real.log_mul, Real.log_pow]

/-- False-world credence along the realized record of `n` rounds starting at `L`. -/
def recordCredence (L m s w : ℝ) (n : ℕ) : ℝ := sigmoid (L + (n : ℝ) * gain m s w)

/-- The closed form agrees with iterating the foundational odds update on the actual
list of perceived round factors. -/
theorem record_as_posterior (L m s w : ℝ) (n : ℕ) :
    recordCredence L m s w n =
      sigmoid (log (PosteriorOdds (exp L) (List.replicate n (exp (gain m s w))))) := by
  simp [recordCredence, PosteriorOdds, Real.log_mul, Real.log_pow]

private theorem increasing_record {L m s w : ℝ} (h : 0 < gain m s w) :
    StrictMono (recordCredence L m s w) ∧ Tendsto (recordCredence L m s w) atTop (𝓝 1) := by
  constructor
  · intro i j hij
    exact sigmoid_strictMono (add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) h) L)
  · exact tendsto_sigmoid_atTop.comp
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const h))

private theorem decreasing_record {L m s w : ℝ} (h : gain m s w < 0) :
    StrictAnti (recordCredence L m s w) ∧ Tendsto (recordCredence L m s w) atTop (𝓝 0) := by
  constructor
  · intro i j hij
    exact sigmoid_strictMono (add_lt_add_right (mul_lt_mul_of_neg_right (Nat.cast_lt.mpr hij) h) L)
  · exact tendsto_sigmoid_atBot.comp
      (tendsto_const_nhds.add_atBot (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg h))

/-- The same asymmetric weights that break one-step neutrality give positive net log
evidence on each paired round. Each round still contains a truthful corrective
report with raw log strength `d`, including when its effective weight is zero. -/
theorem motivated_filter_capture (L : ℝ) {d : ℝ} {u v : Set.Icc (0 : ℝ) 1}
    (hd : 0 < d) (hvu : v < u) :
    sigmoid 0 < discountedExpectedNext 0 d u v ∧
    StrictMono (recordCredence L (2 * (u : ℝ) * d) (2 * (v : ℝ) * d) 0) ∧
    Tendsto (recordCredence L (2 * (u : ℝ) * d) (2 * (v : ℝ) * d) 0) atTop (𝓝 1) := by
  refine ⟨(selective_drift_iff hd u v).mpr hvu, increasing_record ?_⟩
  unfold gain
  nlinarith [mul_lt_mul_of_pos_right (show (v : ℝ) < u from hvu) hd]

/-- A stream containing only corrective evidence cannot by discounting alone drive
credence upwards. Each positive retained strength still accumulates. -/
theorem corrective_only (L : ℝ) {s : ℝ} (hs : 0 < s) :
    StrictAnti (recordCredence L 0 s 0) ∧ Tendsto (recordCredence L 0 s 0) atTop (𝓝 0) :=
  decreasing_record (by unfold gain; linarith)

/-! ## Independent corroboration and restoration of precision -/

/-- Conditional law of an observed binary event with signed log likelihood ratio
`z`. Under either candidate world both possible outcomes have positive probability. -/
def reportLaw (world : Bool) (z : ℝ) : Measure Bool :=
  bernoulliMeasure true false (unitInterval.sigmoid (if world then z else -z))

private instance (world : Bool) (z : ℝ) : IsProbabilityMeasure (reportLaw world z) := by
  unfold reportLaw
  infer_instance

private theorem report_mass (world : Bool) (z : ℝ) :
    (reportLaw world z).real {true} = sigmoid (if world then z else -z) := by
  unfold reportLaw
  apply bernoulliMeasure_real_apply_of_mem_of_notMem <;> simp

private theorem signal_ratio (z : ℝ) : sigmoid z / sigmoid (-z) = exp z := by
  rw [div_eq_iff (sigmoid_pos _).ne', ← sigmoid_mul_rexp_neg, exp_neg]
  field_simp

/-- Under each world the new witness is a separate coordinate of a product law.
The likelihood ratio of hearing both reports is the product of their factors. -/
theorem independent_reports_factor (a b : ℝ) :
    let observed := ({true} : Set Bool) ×ˢ ({true} : Set Bool)
    ((reportLaw true a).prod (reportLaw true b)).real observed /
      ((reportLaw false a).prod (reportLaw false b)).real observed = exp (a + b) := by
  dsimp only
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  change ((reportLaw true a).real {true} * (reportLaw true b).real {true}) /
    ((reportLaw false a).real {true} * (reportLaw false b).real {true}) = _
  simp only [report_mass, Bool.false_eq_true, ite_false, ite_true]
  rw [mul_div_mul_comm, signal_ratio, signal_ratio, exp_add]

/-- Calibrating both binary log likelihoods to the observed separation makes their
joint Bayes factor equal to the Gaussian round's factor. -/
theorem calibrated_reports_match_gaussian (m s w x y : ℝ) :
    let q := (y - x) ^ 2
    let observed := ({true} : Set Bool) ×ˢ ({true} : Set Bool)
    let joint := fun world => (reportLaw world (q * ((m - s) / 2))).prod
      (reportLaw world (q * (-w / 2)))
    (joint true).real observed / (joint false).real observed =
      roundLikelihood m s w x y y / roundLikelihood m s w x y x := by
  dsimp only
  rw [independent_reports_factor, round_likelihood_ratio_at]
  congr 1
  unfold gain
  ring

/-- A broadcast copied onto two outlets is a diagonal observation of one report.
Its factor equals one copy's factor, even when the independent two-report factor
would strictly favor the broadcast more strongly. -/
theorem copied_propaganda {a : ℝ} (ha : 0 < a) :
    let observed := ({true} : Set Bool) ×ˢ ({true} : Set Bool)
    let copy := fun b : Bool => (b, b)
    ((reportLaw true a).map copy).real observed / ((reportLaw false a).map copy).real observed
      = exp a ∧ exp a < exp (a + a) := by
  dsimp only
  have hpre : (fun b : Bool => (b, b)) ⁻¹' (({true} : Set Bool) ×ˢ {true}) = {true} := by
    ext b
    simp
  have hcopy : Measurable (fun b : Bool => (b, b)) := by fun_prop
  have hobs : MeasurableSet (({true} : Set Bool) ×ˢ ({true} : Set Bool)) :=
    (measurableSet_singleton _).prod (measurableSet_singleton _)
  simp only [measureReal_def, Measure.map_apply hcopy hobs, hpre]
  change (reportLaw true a).real {true} / (reportLaw false a).real {true} = _ ∧ _
  constructor
  · simpa only [report_mass, Bool.false_eq_true, ite_false, ite_true] using signal_ratio a
  · exact exp_lt_exp.mpr (show a < a + a by linarith)

/-- A truthful fresh Gaussian factor adds its precision to the calibrated direct
observation. This product identity is what licenses adding a witness precision. -/
theorem corroborating_kernels (s w x z : ℝ) :
    kernel s x z * kernel w x z = kernel (s + w) x z := by
  unfold kernel
  rw [← exp_add]
  congr 1
  ring

/-- Error relative to the actual location is the false report's precision share
times its original error. -/
theorem location_error {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (x y : ℝ) :
    |center s m x y - x| = m / (s + m) * |y - x| := by
  have ht : 0 < s + m := by linarith
  have hx : center s m x y - x = m / (s + m) * (y - x) := by
    unfold center
    field_simp [ht.ne']
    ring
  rw [hx, abs_mul, abs_of_nonneg (div_nonneg hm.le ht.le)]

/-- Every strict increase in truthful precision strictly reduces location error,
even before the listener crosses the midpoint. -/
theorem repair_strictly_reduces_error {s t m x y : ℝ} (hs : 0 ≤ s) (hm : 0 < m)
    (restore : s < t) (falseReport : x ≠ y) :
    |center t m x y - x| < |center s m x y - x| := by
  rw [location_error (hs.trans restore.le) hm, location_error hs hm]
  apply mul_lt_mul_of_pos_right _ (abs_pos.mpr (sub_ne_zero.mpr falseReport.symm))
  exact (div_lt_div_iff_of_pos_left hm (by linarith) (by linarith)).mpr (by linarith)

/-- Distance comparison is independent of the locations and their ordering. -/
theorem closer_to_truth_iff {s m x y : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (hxy : x ≠ y) :
    |center s m x y - x| < |center s m x y - y| ↔ m < s := by
  have ht : 0 < s + m := by linarith
  have hy : center s m x y - y = s / (s + m) * (x - y) := by
    rw [center_relative_to_report ht]
    ring
  rw [location_error hs hm, hy, abs_mul,
    abs_of_nonneg (div_nonneg hs ht.le), abs_sub_comm y x,
    mul_lt_mul_iff_left₀ (abs_pos.mpr (sub_ne_zero.mpr hxy)), div_lt_div_iff_of_pos_right ht]

/-- For any distinct locations the actual round favors the truthful world at
exactly the precision threshold that puts the estimate on its side of the midpoint. -/
theorem truth_recovery_at {s w m x y : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (hm : 0 < m)
    (hxy : x ≠ y) :
    (roundLikelihood m s w x y y / roundLikelihood m s w x y x < 1 ↔ m < s + w) ∧
    (|center (s + w) m x y - x| < |center (s + w) m x y - y| ↔ m < s + w) := by
  refine ⟨?_, closer_to_truth_iff (add_nonneg hs hw) hm hxy⟩
  have hq : 0 < (y - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy.symm)
  rw [round_likelihood_ratio_at, exp_lt_one_iff]
  have sign : (y - x) ^ 2 * gain m s w < 0 ↔ gain m s w < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (b := gain m s w) (c := 0) hq)
  rw [sign]
  unfold gain
  constructor <;> intro h <;> linarith

/-- In the unit-distance binary experiment the first coordinate records the conflict
and the second is fresh testimony. Its recovery threshold also determines the side
of the continuous midpoint at arbitrary separation. -/
theorem truth_recovery {s w m x y : ℝ} (hs : 0 < s) (hw : 0 < w) (hm : 0 < m)
    (hxy : x ≠ y) (budget : m < s + w) (L : ℝ) :
    let observed := ({true} : Set Bool) ×ˢ ({true} : Set Bool)
    let joint := fun world => (reportLaw world ((m - s) / 2)).prod (reportLaw world (-w / 2))
    (joint true).real observed / (joint false).real observed = exp (gain m s w) ∧
    |center (s + w) m x y - x| < |center (s + w) m x y - y| ∧
    StrictAnti (recordCredence L m s w) ∧ Tendsto (recordCredence L m s w) atTop (𝓝 0) := by
  dsimp only
  refine ⟨?_, (truth_recovery_at hs.le hw.le hm hxy).2.mpr budget,
    decreasing_record (by unfold gain; linarith)⟩
  have matched := calibrated_reports_match_gaussian m s w 0 1
  dsimp only at matched
  simpa only [sub_zero, one_pow, one_mul] using
    matched.trans (round_likelihood_ratio m s w)

/-- With a positive recovery margin, the accumulated pre-intervention log odds
give the exact number of repaired rounds needed to cross even odds strictly. -/
theorem below_even_odds_iff {m s w : ℝ} (margin : m < s + w) (L : ℝ) (n : ℕ) :
    recordCredence L m s w n < 1 / 2 ↔ 2 * L / (s + w - m) < (n : ℝ) := by
  have hhalf : (1 / 2 : ℝ) = sigmoid 0 := by norm_num
  rw [recordCredence, hhalf, sigmoid_lt_iff, div_lt_iff₀ (sub_pos.mpr margin)]
  unfold gain
  constructor <;> intro h <;> linarith only [h]

/-- At the threshold all finite records have exactly the prior credence and
the fused estimate lies at the midpoint. Positive but insufficient corroboration
can therefore fail to produce a strict recovery. -/
theorem threshold_tie {s w m : ℝ} (hm : 0 < m) (h : m = s + w) (x y L : ℝ) :
    center (s + w) m x y = (x + y) / 2 ∧
    ∀ n, recordCredence L m s w n = sigmoid L := by
  constructor
  · rw [← h]
    unfold center
    field_simp [show m + m ≠ 0 by linarith]
    ring
  · have hz : gain m s w = 0 := by unfold gain; linarith
    simp [recordCredence, hz]

/-- A single stream contains a unit of favorable log evidence and two units of
correction in every round. Discounting three quarters of the correction reverses
the direction of learning on every completed round. -/
theorem biased_listener_reverses_corrective_record (L : ℝ) :
    ¬ ObjectiveTruth (0 : ℝ) {1} ∧
    (StrictAnti (recordCredence L 2 4 0) ∧ Tendsto (recordCredence L 2 4 0) atTop (𝓝 0)) ∧
    (StrictMono (recordCredence L 2 1 0) ∧ Tendsto (recordCredence L 2 1 0) atTop (𝓝 1)) :=
  ⟨by norm_num [ObjectiveTruth], decreasing_record (by norm_num [gain]),
    increasing_record (by norm_num [gain])⟩

/-- With manipulator precision five, either restoring self-precision from one to
three or adding an independent witness of precision three leaves a positive drift.
Together they reverse the drift and move the estimate across the midpoint. -/
theorem both_repairs_needed (L : ℝ) :
    StrictMono (recordCredence L 5 3 0) ∧ StrictMono (recordCredence L 5 1 3) ∧
    StrictAnti (recordCredence L 5 3 3) ∧ Tendsto (recordCredence L 5 3 3) atTop (𝓝 0) ∧
    center 3 5 0 1 > 1 / 2 ∧ center (1 + 3) 5 0 1 > 1 / 2 ∧
    center (3 + 3) 5 0 1 < 1 / 2 := by
  obtain ⟨hanti, hlim⟩ := decreasing_record (L := L) (m := 5) (s := 3) (w := 3)
    (by norm_num [gain])
  exact ⟨(increasing_record (by norm_num [gain])).1, (increasing_record (by norm_num [gain])).1,
    hanti, hlim, by norm_num [center], by norm_num [center], by norm_num [center]⟩

end

end DDF.MindAndLanguage.DeceptionPropagandaAndSelfDeception
