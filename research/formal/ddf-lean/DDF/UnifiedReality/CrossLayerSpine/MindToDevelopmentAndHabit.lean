import DDF.CorruptionAndFormation.HumanDevelopmentalStages
import DDF.MindAndLanguage.MemoryNarrativeAndSelfContinuity
import DDF.MindAndLanguage.EmbodiedHabitAndWillFormation
import DDF.Interop.ContinuousLyapunovDynamics

/-!
# Embodied formation across a lifespan

Visits count encounters. Effective exposure measures the weighted care received
since an intervention. We calibrate the retention of one practice update to the
exponential of minus one encounter's effective dose. This gives an exact
relation between the remaining habit barrier and a sampled quartic gradient flow.

A separate record tracks who undergoes these changes. Agreement at the developmental
endpoints makes the ordered assessment constant. An explicit infancy assessment
supplies the positive worth and basic claims that persist as recall declines.
-/

namespace DDF.UnifiedReality.CrossLayerSpine.MindToDevelopmentAndHabit

open Filter Set
open scoped Topology NNReal
open DDF.CorruptionAndFormation.HumanDevelopmentalStages
open DDF.MindAndLanguage.EmbodiedHabitAndWillFormation
open DDF.MindAndLanguage.MemoryNarrativeAndSelfContinuity
  (EmbodiedCourse EpisodeView FaithfulAt faithful_reassessment_iff memory_loss_preserves_standing)
open DDF.Reality.TimeCausationAndPersistence
open DDF.Reality.HumanBecomingAndDevelopment (PersonalStanding FullAt endpoint_agreement_iff_constant)
open DDF.Foundations.DynamicalSystemsAndControl (decay relax relax_zero)
open DDF.Interop
open ContinuousLyapunovDynamics (GradientFlow escapeOrbit)

noncomputable section

/-- The past is unrestricted. The first new encounter already receives the late weight. -/
structure LateCare where
  window : Sensitivity
  past : Care
  start : ℕ
  afterCutoff : window.cutoff ≤ start
  amount : ℝ≥0
  positive : 0 < amount

namespace LateCare

def care (p : LateCare) : Care := switchCare p.past p.start p.amount

def exposure (p : LateCare) (n : ℕ) : ℝ :=
  dose p.window p.care (p.start + n) - dose p.window p.past p.start

def levelAt (p : LateCare) (k : Capacity) (n : ℕ) : ℝ :=
  level k (dose p.window p.care (p.start + n))

/-- A dimensionless model calibration for repeated practice during late care. -/
def retention (p : LateCare) : ℝ := Real.exp (-(p.window.late * (p.amount : ℝ)))

theorem exposure_eq (p : LateCare) (n : ℕ) :
    p.exposure n = (n : ℝ) * (p.window.late * (p.amount : ℝ)) := by
  rw [exposure, care, dose_after_switch p.window p.past p.afterCutoff]
  ring

theorem retention_mem (p : LateCare) : p.retention ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (mul_pos p.window.late_pos (by exact_mod_cast p.positive)))⟩

theorem retention_pow (p : LateCare) (n : ℕ) :
    p.retention ^ n = Real.exp (-p.exposure n) := by
  rw [retention, ← Real.exp_nat_mul, p.exposure_eq, mul_neg]

/-- All five thresholds below the ceiling are passed at common visits. Each
capacity can have its own threshold, including one arbitrarily close to one. -/
theorem eventually_above (p : LateCare) {goal : Capacity → ℝ} (hg : ∀ k, goal k < 1) :
    ∀ᶠ n in atTop, ∀ k, goal k < p.levelAt k n := by
  apply eventually_all.mpr
  intro k
  exact (sustained_recovery_limit p.window p.past p.afterCutoff p.positive k).eventually_const_lt
    (hg k)

end LateCare

/-- Both orientations of the zero-field orbit are parametrized by effective exposure. -/
def orientedOrbit : Choice → ℝ → ℝ
  | .virtuous => escapeOrbit
  | .destructive => fun t => -escapeOrbit t

theorem oriented_flow (a : Choice) : GradientFlow 0 (orientedOrbit a) := by
  cases a with
  | virtuous => exact ContinuousLyapunovDynamics.escapeOrbit_flow
  | destructive =>
    intro t
    apply ((ContinuousLyapunovDynamics.escapeOrbit_flow t).neg).congr_deriv
    change -(-(escapeOrbit t ^ 3 - escapeOrbit t - 0)) =
      -((-escapeOrbit t) ^ 3 - -escapeOrbit t - 0)
    ring

theorem oriented_energy_strict (a : Choice) :
    StrictAnti (fun t => ContinuousLyapunovDynamics.V 0 (orientedOrbit a t)) := by
  cases a with
  | virtuous => exact ContinuousLyapunovDynamics.escapeOrbit_energy_strictAnti
  | destructive =>
    have even (x : ℝ) : ContinuousLyapunovDynamics.V 0 (-x) =
        ContinuousLyapunovDynamics.V 0 x := by
      simp only [ContinuousLyapunovDynamics.potential_formula]
      ring
    simpa only [orientedOrbit, even] using ContinuousLyapunovDynamics.escapeOrbit_energy_strictAnti

theorem oriented_limit (a : Choice) : Tendsto (orientedOrbit a) atTop (𝓝 a.site) := by
  cases a with
  | virtuous => exact ContinuousLyapunovDynamics.escapeOrbit_limits.2
  | destructive => exact ContinuousLyapunovDynamics.escapeOrbit_limits.2.neg

/-- The site approached by either orbit is stationary and strictly minimizes
the quartic energy in a neighborhood. -/
theorem site_is_well (a : Choice) :
    GradientFlow 0 (fun _ => a.site) ∧
      ∀ᶠ y in 𝓝 a.site, y ≠ a.site →
        ContinuousLyapunovDynamics.V 0 a.site < ContinuousLyapunovDynamics.V 0 y := by
  have root : ContinuousLyapunovDynamics.V' 0 a.site = 0 := by
    cases a <;> norm_num [Choice.site, ContinuousLyapunovDynamics.V']
  have curvature : 0 < ContinuousLyapunovDynamics.V'' 0 a.site := by
    cases a <;> norm_num [Choice.site, ContinuousLyapunovDynamics.V'']
  exact ⟨(ContinuousLyapunovDynamics.stationary_flow_iff ..).2 root,
    ContinuousLyapunovDynamics.strict_local_min_of_curvature root curvature⟩

/-- At any visit the squared orbit coordinate recovers the fraction of the
initial barrier in the sum of the initial and remaining barriers. The product
form also covers an initial barrier of zero. -/
theorem barrier_orbit_identity (p : LateCare) (a : Choice) (b : ℝ) (n : ℕ) :
    (orientedOrbit a (p.exposure n)) ^ 2 *
        (barrier b a + barrier (practice p.retention b (fun _ => a) n) a) = barrier b a := by
  let t := p.exposure n
  have decay_eq : decay 1 2 t = (p.retention ^ n) ^ 2 := by
    rw [p.retention_pow, sq, ← Real.exp_add]
    unfold decay
    rw [one_mul]
    congr 1
    change -(2 : ℝ) * t = -t + -t
    ring
  have pos : 0 < 1 + decay 1 2 t := by rw [decay_eq]; positivity
  have unit : escapeOrbit t ^ 2 * (1 + (p.retention ^ n) ^ 2) = 1 := by
    rw [← decay_eq, ContinuousLyapunovDynamics.escapeOrbit, inv_pow,
      Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  have oriented : orientedOrbit a t ^ 2 = escapeOrbit t ^ 2 := by
    cases a <;> simp [orientedOrbit]
  rw [practiced_barrier]
  change orientedOrbit a t ^ 2 * _ = _
  rw [oriented, ← one_add_mul, ← mul_assoc, unit, one_mul]

/-- An open neighborhood of the site supports forward trajectories which stay
in the basin, never increase their initial displacement, and converge to the site. -/
def AttractingBasin (b : ℝ) (a : Choice) : Prop :=
  basin b a ∈ 𝓝 a.site ∧ ∀ x ∈ basin b a,
    let path := relax 2 a.site x
    (∀ t : ℝ, 0 ≤ t → path t ∈ basin b a ∧
      HasDerivAt path (-deriv (V b) (path t)) t ∧ dist (path t) a.site ≤ dist x a.site) ∧
    Tendsto path atTop (𝓝 a.site)

theorem stable_basin_of_capture {b : ℝ} {a : Choice} (capture : CapturesCue b a) :
    AttractingBasin b a := by
  have neutral : (0 : ℝ) ∈ basin b a := by simpa only [relax_zero] using (capture.1 0 le_rfl).1
  have neighborhood : basin b a ∈ 𝓝 a.site := by
    cases a with
    | destructive =>
      change 0 < -b at neutral
      exact Iio_mem_nhds (show (-1 : ℝ) < -b by linarith)
    | virtuous =>
      change -b < 0 at neutral
      exact Ioi_mem_nhds (show -b < (1 : ℝ) by linarith)
  refine ⟨neighborhood, fun x hx => ?_⟩
  have branch := basin_attraction (mem_of_mem_nhds neighborhood) hx
  refine ⟨fun t ht => ⟨(branch.1 t ht).1, (branch.1 t ht).2, ?_⟩, branch.2⟩
  have weight : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  simpa only [Real.dist_eq, relax, decay, add_sub_cancel_left, abs_mul,
    abs_of_pos (Real.exp_pos _), mul_one] using
    (mul_le_mul_of_nonneg_left weight (abs_nonneg (x - a.site)))

/-- Practice, cue capture and the quartic orbit all select the same site.
The two energies have distinct formulas. Their quantitative link is the
barrier identity at the visits of this particular care history. -/
structure FormationAt (p : LateCare) (b : ℝ) (a : Choice) : Prop where
  practice_limit : Tendsto (practice p.retention b (fun _ => a)) atTop (𝓝 a.site)
  attraction : ∀ᶠ n in atTop, let trained := practice p.retention b (fun _ => a) n
                              CapturesCue trained a ∧ AttractingBasin trained a
  flow : GradientFlow 0 (orientedOrbit a)
  descends : StrictAnti (fun t => ContinuousLyapunovDynamics.V 0 (orientedOrbit a t))
  sampled_limit : Tendsto (fun n => orientedOrbit a (p.exposure n)) atTop (𝓝 a.site)
  well : GradientFlow 0 (fun _ => a.site) ∧
    ∀ᶠ y in 𝓝 a.site, y ≠ a.site →
      ContinuousLyapunovDynamics.V 0 a.site < ContinuousLyapunovDynamics.V 0 y
  balance : ∀ n, orientedOrbit a (p.exposure n) ^ 2 *
    (barrier b a + barrier (practice p.retention b (fun _ => a) n) a) = barrier b a

/-- Away from the target, the initial barrier is positive and the measured
barrier fraction determines the squared orbit coordinate. -/
theorem FormationAt.barrier_ratio {p : LateCare} {b : ℝ} {a : Choice} (f : FormationAt p b a)
    (hb : b ≠ a.site) (n : ℕ) :
    orientedOrbit a (p.exposure n) ^ 2 =
      barrier b a / (barrier b a + barrier (practice p.retention b (fun _ => a) n) a) := by
  have initial : 0 < barrier b a := by
    cases a with
    | virtuous => exact sq_pos_of_ne_zero (sub_ne_zero.mpr hb.symm)
    | destructive =>
      change b ≠ -1 at hb
      exact sq_pos_of_ne_zero (show 1 + b ≠ 0 from fun h => hb (by linarith))
  have total : 0 < barrier b a + barrier (practice p.retention b (fun _ => a) n) a := by
    rw [practiced_barrier]
    exact add_pos_of_pos_of_nonneg initial (mul_nonneg (sq_nonneg _) initial.le)
  exact (eq_div_iff total.ne').2 (f.balance n)

/-- For admissible starting biases the two measurements are actual crossing
work. The product law includes the target itself, where both costs vanish. -/
theorem FormationAt.crossing_work {p : LateCare} {b : ℝ} {a : Choice} (f : FormationAt p b a)
    (hb : b ∈ Icc (-1) 1) (n : ℕ) :
    let initial := crossingBarrier b a
    let remaining := crossingBarrier (practice p.retention b (fun _ => a) n) a
    let coordinate := orientedOrbit a (p.exposure n)
    coordinate ^ 2 * (initial + remaining) = initial ∧
      (b ≠ a.site → coordinate ^ 2 = initial / (initial + remaining)) := by
  dsimp only
  rw [practiced_crossingBarrier ⟨p.retention_mem.1.le, p.retention_mem.2.le⟩ hb,
    crossingBarrier_eq_of_mem hb, ← practiced_barrier]
  exact ⟨f.balance n, fun h => f.barrier_ratio h n⟩

theorem formation_at (p : LateCare) (b : ℝ) (a : Choice) : FormationAt p b a := by
  have limit : Tendsto (practice p.retention b (fun _ => a)) atTop (𝓝 a.site) := by
    by_cases h : b = a.site
    · subst b
      change Tendsto (fun n => practice p.retention a.site (fun _ => a) n) atTop (𝓝 a.site)
      simpa only [constant_practice, sub_self, mul_zero, add_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => a.site) atTop (𝓝 a.site))
    · exact (asymptotic_formation p.retention_mem a h).1
  have clock : Tendsto p.exposure atTop atTop := by
    change Tendsto (fun n => p.exposure n) atTop atTop
    simpa only [LateCare.exposure_eq] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
        (mul_pos p.window.late_pos (show (0 : ℝ) < p.amount by exact_mod_cast p.positive))
  refine ⟨limit, ?_, oriented_flow a, oriented_energy_strict a, (oriented_limit a).comp clock,
    site_is_well a, barrier_orbit_identity p a b⟩
  have captures : ∀ᶠ n in atTop, CapturesCue (practice p.retention b (fun _ => a) n) a := by
    cases a with
    | destructive =>
      filter_upwards [limit.eventually_lt_const (show Choice.destructive.site < 0 by norm_num [Choice.site])]
        with n hn using capture_of_signed_bias.1 hn
    | virtuous =>
      filter_upwards [limit.eventually_const_lt (show 0 < Choice.virtuous.site by norm_num [Choice.site])]
        with n hn using capture_of_signed_bias.2 hn
  exact captures.mono fun _ h => ⟨h, stable_basin_of_capture h⟩

/-- The chart and the developmental rule agree at infancy. These structural
data allow any initial worth and protection set. -/
structure LifeRecord (S C : Type*) [PersistenceModel S ℕ] where
  course : EmbodiedCourse S
  view : S → EpisodeView S
  calendar : Calendar
  rule : Assessment C
  chart : S → PersonalStanding C
  ordered : Monotone rule
  endpoints : rule ⊤ = rule ⊥
  grounded : ∀ s t, SameBearer s t → chart s = chart t
  infant : chart (course.stage 0) = rule ⊥
  decline : ∀ t, calendar.onset Phase.LateLife ≤ t →
    (view (course.stage (t + 1))).recall ≤ (view (course.stage t)).recall

variable {S C : Type*} [m : PersistenceModel S ℕ]

/-- Monotonicity and endpoint agreement determine constancy at every input. -/
theorem LifeRecord.rule_eq_initial (r : LifeRecord S C) (x : Phase × Set Capacity) :
    r.rule x = r.rule ⊥ :=
  (endpoint_agreement_iff_constant r.ordered).mp r.endpoints.symm x ⊥

/-- A specified positive worth and a nonempty set of basic claims protected
by an assessment. The assessment may also recognize additional claims. -/
structure PositiveStanding (worth : ℝ) (basic : Set C) (assessment : PersonalStanding C) : Prop where
  worth_pos : 0 < worth
  basic_nonempty : basic.Nonempty
  full : FullAt worth basic assessment

/-- The infancy repertoire is empty under any history. From the onset of late
life recall may fall to zero. The chart and developmental assessment agree on
both worth and the entire set of protection claims at every visit. -/
structure LifespanStanding (r : LifeRecord S C) (p : LateCare) : Prop where
  infancy : r.calendar.phaseAt 0 = Phase.Infancy ∧ repertoire (dose p.window p.care 0) = ∅
  recall_order : Antitone fun n => (r.view (r.course.stage (r.calendar.onset Phase.LateLife + n))).recall
  standing : ∀ t, bearerOf (r.course.stage t) = bearerOf (r.course.stage 0) ∧
    r.chart (r.course.stage t) = r.rule ⊥ ∧
    standingAt r.rule r.calendar p.window p.care t = r.chart (r.course.stage t)
  narrative : ∀ u v, ∀ story : List S, FaithfulAt (r.course.stage u) story →
    r.course.stage u ∈ story → (FaithfulAt (r.course.stage v) story ↔ u ≤ v)

/-- An ethical anchor at infancy supplies the worth and entitlements for
both assessments at every visit, including visits with zero recall. -/
theorem LifespanStanding.of_infant_anchor {r : LifeRecord S C} {p : LateCare}
    (life : LifespanStanding r p) {worth : ℝ} {basic : Set C}
    (anchor : PositiveStanding worth basic (r.chart (r.course.stage 0))) (t : ℕ) :
    PositiveStanding worth basic (r.chart (r.course.stage t)) ∧
      PositiveStanding worth basic (standingAt r.rule r.calendar p.window p.care t) := by
  obtain ⟨_, chart, agreement⟩ := life.standing t
  rw [agreement, chart, ← r.infant]
  exact ⟨anchor, anchor⟩

theorem lifespan_standing (r : LifeRecord S C) (p : LateCare) : LifespanStanding r p := by
  let late := r.calendar.onset Phase.LateLife
  let lateView := fun s : S => r.view (r.course.stage (late + m.date s))
  have drops (n : ℕ) : (lateView (r.course.stage (n + 1))).recall ≤
      (lateView (r.course.stage n)).recall := by
    simpa only [lateView, r.course.dated, Nat.add_assoc] using
      r.decline (late + n) (Nat.le_add_right ..)
  obtain ⟨hRecall, same⟩ :=
    memory_loss_preserves_standing r.course lateView r.chart r.grounded drops
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [r.calendar.first] using r.calendar.phase_at_onset Phase.Infancy
  · ext k
    simp [repertoire, dose, level_pos_iff]
  · simpa only [lateView, r.course.dated, late] using hRecall
  · intro t
    have chart := (same t).2.trans r.infant
    exact ⟨(same t).1, chart, (r.rule_eq_initial _).trans chart.symm⟩
  · intro u v story faithful included
    rw [faithful_reassessment_iff faithful included]
    have sameBearer : SameBearer (r.course.stage u) (r.course.stage v) :=
      Quotient.exact ((same u).1.trans (same v).1.symm)
    simp only [AttributableAt, r.course.dated, sameBearer, and_true]

/-- Below the neutral bias, failure to carry out the preferred act is exactly
the absence of an affordable continuous crossing of the habit ridge. -/
theorem akrasia_iff_no_crossing {v : Evaluation} (hv : ValueGood v) {b : ℝ}
    (hb : b ∈ Icc (-1) 1) (neg : b < 0) (c : Encounter) :
    execute v c b = .destructive ↔ ¬ CanCross c b := by
  rw [akrasia_iff hv ((impulse_iff_bias b).1.mpr neg), crossing_budget_iff c hb, not_le]

/-- At least one encounter can fund and consolidate the preferred act from
every admissible starting bias, including the destructive endpoint. -/
theorem support_available {b : ℝ} (hb : b ∈ Icc (-1) 1) : AssistedAt Witnesses.supported b := by
  refine ⟨(demand_antitone hb.1 hb.2 _).trans ?_, rfl, rfl⟩
  norm_num [demand, capacity, Witnesses.supported, barrier]

/-- A funded prefix secures selection at every later visit. At those visits
a continuous path from the neutral cue is feasible exactly when the
encounter can cover fatigue. -/
structure ReleaseAt (p : LateCare) (cal : Calendar) (b θ : ℝ) (v : Evaluation)
    (goal : Capacity → ℝ) (N : ℕ) : Prop where
  phase : cal.phaseAt (p.start + N) = Phase.LateLife
  capacities : ∀ k i, goal i < p.levelAt i (N + k)
  choices : ∀ schedule : ℕ → Encounter, (∀ j < N, AssistedAt (schedule j) b) →
    ∀ k, let bias := history p.retention v schedule b (N + k)
         θ < bias ∧ CapturesCue bias .virtuous ∧ AttractingBasin bias .virtuous ∧
           execute v (schedule (N + k)) bias = .virtuous

/-- Capture puts the neutral cue inside the virtuous basin. An actual path
from that cue exists precisely when this visit's budget covers fatigue. -/
theorem ReleaseAt.feasible_iff {p : LateCare} {cal : Calendar} {b θ : ℝ} {v : Evaluation}
    {goal : Capacity → ℝ} {N : ℕ} (release : ReleaseAt p cal b θ v goal N)
    (schedule : ℕ → Encounter) (help : ∀ j < N, AssistedAt (schedule j) b) (k : ℕ) :
    let bias := history p.retention v schedule b (N + k)
    let c := schedule (N + k)
    CanCrossFrom c bias 0 .virtuous ↔ (c.fatigue : ℝ) ≤ capacity c := by
  let bias := history p.retention v schedule b (N + k)
  have capture := (release.choices schedule help k).2.1
  have neutral : (0 : ℝ) ∈ basin bias .virtuous := by
    simpa only [relax_zero] using (capture.1 0 le_rfl).1
  exact neutral_crossing_budget_iff _ (neg_lt_zero.mp (show -bias < 0 from neutral)).le

/-- Feasible action from the neutral cue persists throughout a release
exactly for schedules that cover fatigue at every subsequent visit. -/
theorem ReleaseAt.sustained_feasibility_iff {p : LateCare} {cal : Calendar} {b θ : ℝ}
    {v : Evaluation} {goal : Capacity → ℝ} {N : ℕ} (release : ReleaseAt p cal b θ v goal N)
    (schedule : ℕ → Encounter) (help : ∀ j < N, AssistedAt (schedule j) b) :
    (∀ k, CanCrossFrom (schedule (N + k)) (history p.retention v schedule b (N + k)) 0 .virtuous) ↔
      ∀ k, ((schedule (N + k)).fatigue : ℝ) ≤ capacity (schedule (N + k)) :=
  forall_congr' (release.feasible_iff schedule help)

theorem common_release (p : LateCare) (cal : Calendar) {b θ : ℝ} {v : Evaluation}
    (hb : b ∈ Icc (-1) 1) (hθ : θ ∈ Ico 0 1) (hv : ValueGood v)
    {goal : Capacity → ℝ} (hg : ∀ k, goal k < 1) : ∃ N, ReleaseAt p cal b θ v goal N := by
  have rate : p.retention ∈ Icc (0 : ℝ) 1 := ⟨p.retention_mem.1.le, p.retention_mem.2.le⟩
  have practiced := (formation_at p b .virtuous).practice_limit
  have crosses := practiced.eventually_const_lt (show θ < Choice.virtuous.site from hθ.2)
  obtain ⟨N, after⟩ := eventually_atTop.mp
    (((p.eventually_above hg).and crosses).and (eventually_ge_atTop (cal.onset Phase.LateLife)))
  obtain ⟨⟨_, high⟩, old⟩ := after N le_rfl
  refine ⟨N, cal.late_life_persists (by omega), fun k => (after (N + k) (Nat.le_add_right ..)).1.1, ?_⟩
  intro schedule help k
  have atRelease := assisted_prefix rate hb.2 hv schedule N help
  have above : θ < history p.retention v schedule b N := atRelease ▸ high
  have upper : history p.retention v schedule b N ≤ 1 := by
    rw [atRelease, constant_practice]
    change 1 + p.retention ^ N * (b - 1) ≤ 1
    linarith only [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg rate.1 N) (sub_nonpos.mpr hb.2)]
  have released := release_preserves_choice rate ⟨hθ.1.trans_lt above, upper⟩ hv
    (fun j => schedule (N + j)) k
  dsimp only
  rw [history_restart p.retention b v schedule N k]
  have capture := capture_of_signed_bias.2 ((hθ.1.trans_lt above).trans_le released.1.1)
  exact ⟨above.trans_le released.1.1, capture, stable_basin_of_capture capture, released.2⟩

/-- A single embodied course can be assessed while care and practice change.
Both repeated choices have attracting wells. A finite funded prefix can secure
release above any submaximal target even from the destructive endpoint. -/
theorem LifespanFormationTheorem (r : LifeRecord S C) (p : LateCare) {b θ : ℝ}
    {v : Evaluation} (hb : b ∈ Icc (-1) 1) (hθ : θ ∈ Ico 0 1) (hv : ValueGood v)
    {goal : Capacity → ℝ} (hg : ∀ k, goal k < 1) :
    LifespanStanding r p ∧ (∀ a, FormationAt p b a) ∧
    (∀ i j n, i < j → 0 < p.levelAt j n → response 1 < p.levelAt i n) ∧
    (∀ n > 0, adaptiveScore (dose p.window (switchCare p.past p.start 0) (p.start + n)) <
      adaptiveScore (dose p.window p.care (p.start + n))) ∧
    (b < 0 → ∀ c, execute v c b = .destructive ↔ ¬ CanCross c b) ∧
    AssistedAt Witnesses.supported b ∧ ∃ N, ReleaseAt p r.calendar b θ v goal N := by
  exact ⟨lifespan_standing r p, formation_at p b, fun _ _ _ hij hj => prerequisite_margin hij hj,
    fun _ hn => recovery_strictly_beats_continued_deprivation p.window p.past p.afterCutoff hn p.positive,
    fun neg => akrasia_iff_no_crossing hv hb neg, support_available hb,
    common_release p r.calendar hb hθ hv hg⟩

namespace CompleteLoss

open DDF.MindAndLanguage.MemoryNarrativeAndSelfContinuity.RecallWitness (course fullCare)

/-- One tracked episode is accessible at the onset of late life. Its dated
account is retained after the episode ceases to be accessible. -/
def view (s : RenewalStage) : EpisodeView RenewalStage where
  accessible := if s.tick = 4 then {s} else ∅
  autobiography := if 4 ≤ s.tick then [⟨s.stock, 4⟩] else []

private theorem recall_at (stock : Bool) (t : ℕ) :
    (view ((course stock).stage t)).recall = if t = 4 then 1 else 0 := by
  by_cases atOnset : t = 4 <;> simp [EpisodeView.recall, view, course, atOnset]

def record (stock : Bool) : LifeRecord RenewalStage Unit where
  course := course stock
  view := view
  calendar := exampleCalendar
  rule := commonStanding
  chart := fun s => fullCare (bearerOf s)
  ordered := fun _ _ _ => le_rfl
  endpoints := rfl
  grounded := fun _ _ same => congrArg fullCare (Quotient.sound same)
  infant := rfl
  decline := by
    intro t ht
    change 4 ≤ t at ht
    rw [recall_at, recall_at]
    simp [show t + 1 ≠ 4 by omega]

/-- Unit care starts at the first visit after the loss, following deprivation. -/
def plan : LateCare :=
  ⟨exampleWindow, deprived, 5, by decide, 1, by norm_num⟩

theorem infant_anchor (stock : Bool) :
    PositiveStanding 1 univ ((record stock).chart ((record stock).course.stage 0)) :=
  ⟨zero_lt_one, ⟨(), mem_univ ()⟩, rfl, Subset.rfl⟩

/-- With the same visits and recall scores, a constant assessment can withhold
all standing while satisfying the structural laws at every visit. -/
def zeroRecord (stock : Bool) : LifeRecord RenewalStage Unit :=
  { record stock with
    rule := fun _ => (0, ∅)
    chart := fun _ => (0, ∅)
    ordered := fun _ _ _ => le_rfl
    endpoints := rfl
    grounded := fun _ _ _ => rfl
    infant := rfl }

theorem zero_standing_without_anchor (stock : Bool) (p : LateCare) :
    let r := zeroRecord stock
    LifespanStanding r p ∧
      (∀ t, standingAt r.rule r.calendar p.window p.care t = (0, ∅)) ∧
      ¬ ∃ worth basic, PositiveStanding worth basic (r.chart (r.course.stage 0)) := by
  refine ⟨lifespan_standing _ _, fun _ => rfl, ?_⟩
  rintro ⟨worth, basic, anchor⟩
  exact anchor.worth_pos.ne' (show 0 = worth from anchor.full.1).symm

/-- Starting at maximum destructive bias, the release conclusion is compatible
with permanent loss of the tracked episode. At every follow-up the person has
full standing and the recorded account of the lost episode remains faithful. -/
theorem recovery_after_complete_loss (stock : Bool) :
    let r := record stock
    let score := fun t => (r.view (r.course.stage t)).recall
    score 0 = 0 ∧ score 4 = 1 ∧
    ∃ N, ReleaseAt plan r.calendar (-1) (1 / 2) Witnesses.values (fun _ => 1 / 2) N ∧
      ∀ k, let t := plan.start + (N + k)
           score t = 0 ∧ bearerOf (r.course.stage t) = bearerOf (r.course.stage 0) ∧
           standingAt r.rule r.calendar plan.window plan.care t = (1, univ) ∧
           FaithfulAt (r.course.stage t) (r.view (r.course.stage t)).autobiography := by
  let r := record stock
  obtain ⟨life, _, _, _, _, _, N, release⟩ := LifespanFormationTheorem r plan
    (b := -1) (θ := 1 / 2) (goal := fun _ => 1 / 2) (by constructor <;> norm_num)
    (by constructor <;> norm_num) Witnesses.both_resources_bind.1 (fun _ => by norm_num)
  refine ⟨(recall_at stock 0).trans (by decide), (recall_at stock 4).trans (by decide),
    N, release, ?_⟩
  intro k
  let t := plan.start + (N + k)
  have later : 4 < t := by dsimp [t, plan]; omega
  have atVisit := life.standing t
  have ethics := (life.of_infant_anchor (infant_anchor stock) t).2
  refine ⟨(recall_at stock t).trans (ite_eq_right later.ne'), atVisit.1,
    Prod.ext ethics.full.1 (Subset.antisymm (subset_univ _) ethics.full.2), ?_⟩
  have report : (r.view (r.course.stage t)).autobiography = [r.course.stage 4] := by
    simp [r, record, view, course, later.le]
  have original : FaithfulAt (r.course.stage 4) [r.course.stage 4] :=
    ⟨List.pairwise_singleton .., fun e he => (List.mem_singleton.mp he) ▸ attributableAt_self _⟩
  change FaithfulAt (r.course.stage t) (r.view (r.course.stage t)).autobiography
  rw [report]
  exact (life.narrative 4 t _ original (by simp)).2 later.le

end CompleteLoss

#print axioms LifespanFormationTheorem
#print axioms FormationAt.crossing_work
#print axioms ReleaseAt.sustained_feasibility_iff
#print axioms CompleteLoss.zero_standing_without_anchor
#print axioms CompleteLoss.recovery_after_complete_loss

end

end DDF.UnifiedReality.CrossLayerSpine.MindToDevelopmentAndHabit
