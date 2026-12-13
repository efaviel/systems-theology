import DDF.Foundations.InformationAndCoding
import DDF.Reality.HumanBecomingAndDevelopment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.UnitInterval

/-!
# Assisted performance and independent mastery

For one skill, independent mastery is the fraction of a standardized task completed
unaided. AI assistance supplies a fraction of the remaining work. Enrollment is an
administrative observation. Practice can change retained mastery between submissions.
An assessment specifies which skills it probes, its cutoffs, and its assistance caps.
Skill profiles vary independently unless the caller supplies additional transfer assumptions.
-/

namespace DDF.Extensions.PedagogyAndAuthenticMastery

open DDF.Foundations.InformationAndCoding
open DDF.Reality.HumanBecomingAndDevelopment
open Filter
open scoped Topology

noncomputable section

abbrev Level : Type := unitInterval

/-- The tool completes fraction `aid` of the work left by the learner. -/
def assistedScore (mastery aid : Level) : Level :=
  ⟨mastery + (aid : ℝ) * (1 - mastery), by
    constructor
    · exact add_nonneg mastery.2.1 (mul_nonneg aid.2.1 (sub_nonneg.mpr mastery.2.2))
    · nlinarith [mul_nonneg (sub_nonneg.mpr aid.2.2) (sub_nonneg.mpr mastery.2.2)]⟩

private theorem score_bounds (m a : Level) :
    (m : ℝ) ≤ assistedScore m a ∧ (assistedScore m a : ℝ) ≤ m + (a : ℝ) := by
  change _ ≤ _ + _ * _ ∧ _ + _ * _ ≤ _
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg a.2.1 (sub_nonneg.mpr m.2.2))
  · nlinarith [mul_nonneg a.2.1 m.2.1]

private theorem score_mono_aid (m : Level) {a b : Level} (h : a ≤ b) :
    assistedScore m a ≤ assistedScore m b :=
  add_le_add (le_refl (m : ℝ)) (mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ b from h)
    (sub_nonneg.mpr m.2.2))

private theorem unaided_score (m : Level) : assistedScore m 0 = m :=
  Subtype.ext (by simp [assistedScore])

private theorem novice_score (a : Level) : assistedScore 0 a = a :=
  Subtype.ext (by simp [assistedScore])

/-- Least independent mastery capable of reaching a cutoff with the permitted aid.
When the aid alone reaches the cutoff, the lower bound is zero. -/
def requiredMastery (cap cutoff : Level) : Level :=
  if h : cutoff ≤ cap then 0 else
    ⟨((cutoff : ℝ) - cap) / (1 - cap), by
      have hlt : (cap : ℝ) < cutoff := lt_of_not_ge h
      exact unitInterval.div_mem (sub_nonneg.mpr hlt.le)
        (sub_nonneg.mpr cap.2.2) (sub_le_sub_right cutoff.2.2 _)⟩

/-- An exact inverse inequality, including unlimited aid and boundary cutoffs. -/
theorem requiredMastery_le_iff (cap cutoff m : Level) :
    requiredMastery cap cutoff ≤ m ↔ cutoff ≤ assistedScore m cap := by
  unfold requiredMastery
  split
  next h =>
    have hcm : (cap : ℝ) ≤ (assistedScore m cap : ℝ) := by
      change _ ≤ _ + _ * _
      nlinarith [mul_nonneg m.2.1 (sub_nonneg.mpr cap.2.2)]
    exact iff_of_true m.2.1 (h.trans hcm)
  next h =>
    have hlt : (cap : ℝ) < cutoff := lt_of_not_ge h
    have hd : 0 < 1 - (cap : ℝ) := by linarith [cutoff.2.2]
    change ((cutoff : ℝ) - cap) / (1 - cap) ≤ m ↔ (cutoff : ℝ) ≤ m + (cap : ℝ) * (1 - m)
    rw [div_le_iff₀ hd]
    constructor <;> intro h' <;> linarith only [h']

/-- Every point of the identification interval is attained by a permitted aid level. -/
theorem compatible_iff_interval (cap score m : Level) :
    (∃ a : Level, a ≤ cap ∧ assistedScore m a = score) ↔
      requiredMastery cap score ≤ m ∧ m ≤ score := by
  rw [requiredMastery_le_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨score_mono_aid m ha, (score_bounds m a).1⟩
  · rintro ⟨upper, lower⟩
    by_cases perfect : (m : ℝ) = 1
    · have heq : m = score := le_antisymm lower (show (score : ℝ) ≤ m by
        rw [perfect]; exact score.2.2)
      exact ⟨0, cap.2.1, (unaided_score m).trans heq⟩
    · have hd : 0 < 1 - (m : ℝ) := sub_pos.mpr (lt_of_le_of_ne m.2.2 perfect)
      let a : Level := ⟨((score : ℝ) - m) / (1 - m),
        unitInterval.div_mem (sub_nonneg.mpr lower) hd.le (sub_le_sub_right score.2.2 _)⟩
      change (score : ℝ) ≤ m + (cap : ℝ) * (1 - m) at upper
      refine ⟨a, (div_le_iff₀ hd).mpr (by linarith), Subtype.ext ?_⟩
      change _ + (_ / _) * _ = _
      rw [div_mul_cancel₀ _ hd.ne']
      ring

private theorem required_le_score (cap score : Level) : requiredMastery cap score ≤ score :=
  (requiredMastery_le_iff ..).2 (score_bounds score cap).1

/-- Both extreme independent performances can produce exactly the given score. -/
theorem compatible_endpoints (cap score : Level) :
    (∃ a : Level, a ≤ cap ∧ assistedScore (requiredMastery cap score) a = score) ∧
      assistedScore score 0 = score :=
  ⟨(compatible_iff_interval ..).2 ⟨le_rfl, required_le_score ..⟩, unaided_score _⟩

/-- The enrollment bit is recorded alongside the submitted score. The aid level
and independent contribution are latent. -/
structure Submission (cap : Level) where
  enrolled : Bool
  independent : Level
  aid : Level
  withinCap : aid ≤ cap

def Submission.transcript {cap : Level} (s : Submission cap) : Bool × Level :=
  (s.enrolled, assistedScore s.independent s.aid)

/-- At either enrollment status the entire width of the aid cap occurs in one fiber. -/
theorem enrollment_score_collision (cap : Level) (enrolled : Bool) :
    ∃ x y : Submission cap, x.transcript = (enrolled, cap) ∧
      y.transcript = x.transcript ∧ x.independent = 0 ∧ y.independent = cap := by
  refine ⟨⟨enrolled, 0, cap, le_rfl⟩, ⟨enrolled, cap, 0, cap.2.1⟩, ?_, ?_, rfl, rfl⟩ <;>
    simp [Submission.transcript, novice_score, unaided_score]

/-- The midpoint of the sharp interval is a feasible, score-specific estimate. -/
def midpointEstimate (cap score : Level) : ℝ := ((requiredMastery cap score : ℝ) + score) / 2

/-- Conditional minimax radius on one observable record. The endpoints force the
lower bound for every estimate and the interval midpoint attains it. -/
theorem scorewise_estimation_iff (cap score : Level) (enrolled : Bool) (ε : ℝ) :
    (∃ q : ℝ, ∀ s : Submission cap, s.transcript = (enrolled, score) →
      |q - s.independent| ≤ ε) ↔ ((score : ℝ) - requiredMastery cap score) / 2 ≤ ε := by
  constructor
  · rintro ⟨q, bound⟩
    obtain ⟨⟨a, allowed, low⟩, high⟩ := compatible_endpoints cap score
    have left := (abs_le.mp (bound ⟨enrolled, _, a, allowed⟩ (Prod.ext rfl low))).2
    have right := (abs_le.mp (bound ⟨enrolled, score, 0, cap.2.1⟩ (Prod.ext rfl high))).1
    change q - (requiredMastery cap score : ℝ) ≤ ε at left
    change -ε ≤ q - (score : ℝ) at right
    linarith
  · intro radius
    refine ⟨midpointEstimate cap score, fun s obs => ?_⟩
    have out : assistedScore s.independent s.aid = score := congrArg Prod.snd obs
    obtain ⟨lo, hi⟩ := (compatible_iff_interval cap score s.independent).1 ⟨_, s.withinCap, out⟩
    change (requiredMastery cap score : ℝ) ≤ s.independent at lo
    change (s.independent : ℝ) ≤ score at hi
    rw [midpointEstimate, abs_le]
    constructor <;> linarith

theorem midpoint_error_le (cap : Level) (s : Submission cap) :
    |midpointEstimate cap s.transcript.2 - s.independent| ≤ (cap : ℝ) / 2 := by
  let y := s.transcript.2
  have interval := (compatible_iff_interval cap y s.independent).1 ⟨s.aid, s.withinCap, rfl⟩
  obtain ⟨a, ha, prod⟩ := (compatible_endpoints cap y).1
  have width := (score_bounds (requiredMastery cap y) a).2
  rw [prod] at width
  have hm : (requiredMastery cap y : ℝ) ≤ s.independent := interval.1
  have hy : (s.independent : ℝ) ≤ y := interval.2
  have hac : (a : ℝ) ≤ cap := ha
  change |((requiredMastery cap y : ℝ) + y) / 2 - s.independent| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- Exact minimax error over all estimators using enrollment and submitted output. -/
theorem uniform_estimation_iff (cap : Level) (ε : ℝ) :
    (∃ estimate : Bool × Level → ℝ, ∀ s : Submission cap,
      |estimate s.transcript - s.independent| ≤ ε) ↔ (cap : ℝ) / 2 ≤ ε := by
  constructor
  · rintro ⟨estimate, bound⟩
    obtain ⟨x, y, _, same, hx, hy⟩ := enrollment_score_collision cap true
    have bx := (abs_le.mp (bound x)).2
    have by' := (abs_le.mp (bound y)).1
    rw [hx] at bx
    rw [same, hy] at by'
    change estimate x.transcript - 0 ≤ ε at bx
    linarith
  · exact fun h => ⟨fun o => midpointEstimate cap o.2, fun s => (midpoint_error_le cap s).trans h⟩

def ThresholdIdentifiable (cap target : Level) : Prop :=
  ∃ judge : Bool × Level → Prop, ∀ s : Submission cap, judge s.transcript ↔ target ≤ s.independent

/-- An arbitrary decision rule succeeds precisely when the target score itself
has no compatible mastery below target. The ordinary cutoff then works. -/
theorem identifiable_iff_fixed (cap target : Level) :
    ThresholdIdentifiable cap target ↔ requiredMastery cap target = target := by
  constructor
  · intro ident
    by_contra h
    have below := lt_of_le_of_ne (required_le_score cap target) h
    obtain ⟨a, ha, same⟩ := (compatible_endpoints cap target).1
    let x : Submission cap := ⟨true, requiredMastery cap target, a, ha⟩
    let y : Submission cap := ⟨true, target, 0, cap.2.1⟩
    have obs : x.transcript = y.transcript := by simp [x, y, Submission.transcript, same, unaided_score]
    have different : (target ≤ x.independent) ≠ (target ≤ y.independent) := by
      exact fun eq => below.not_ge (eq.mpr (show target ≤ target from le_rfl))
    obtain ⟨judge, hj⟩ := ident
    exact (no_readout_of_collision (target := fun s : Submission cap => target ≤ s.independent)
      obs different) ⟨judge, fun s => propext (hj s)⟩
  · intro fixed
    refine ⟨fun o => target ≤ o.2, fun s => ⟨fun h => ?_, fun h => h.trans (score_bounds ..).1⟩⟩
    rw [← fixed]
    exact (requiredMastery_le_iff ..).2 (h.trans (score_mono_aid _ s.withinCap))

/-- Interior thresholds require unaided observations for universal classification.
Perfect performance can also be identified under any strictly subunit cap. -/
theorem identifiable_iff (cap target : Level) :
    ThresholdIdentifiable cap target ↔ target = 0 ∨ cap = 0 ∨ (target = 1 ∧ cap < 1) := by
  rw [identifiable_iff_fixed]
  by_cases h : target ≤ cap
  · rw [requiredMastery, dite_eq_left h]
    constructor
    · exact fun eq => Or.inl eq.symm
    · rintro (rfl | rfl | ⟨rfl, small⟩)
      · rfl
      · exact le_antisymm target.2.1 h
      · exact (small.not_ge h).elim
  · have ht : (cap : ℝ) < target := lt_of_not_ge h
    have hd : 0 < 1 - (cap : ℝ) := by linarith [target.2.2]
    rw [requiredMastery, dite_eq_right h, Subtype.ext_iff]
    change ((target : ℝ) - cap) / (1 - cap) = target ↔ _
    rw [div_eq_iff hd.ne']
    constructor
    · intro heq
      have hz : (cap : ℝ) * (1 - target) = 0 := by linarith only [heq]
      rcases mul_eq_zero.mp hz with hc | hg
      · exact Or.inr (Or.inl (Subtype.ext hc))
      · exact Or.inr (Or.inr ⟨Subtype.ext (by change (target : ℝ) = 1; linarith),
          show (cap : ℝ) < 1 by linarith⟩)
    · rintro (rfl | rfl | ⟨rfl, _⟩)
      · exact (h cap.2.1).elim
      · simp
      · simp

/-- Whenever identification fails, a false pass and a genuinely qualified learner
can submit exactly the target score at either enrollment status. -/
theorem target_score_collision_iff (cap target : Level) (enrolled : Bool) :
    (∃ x y : Submission cap, x.transcript = (enrolled, target) ∧
      y.transcript = x.transcript ∧ x.independent < target ∧ y.independent = target) ↔
      ¬ ThresholdIdentifiable cap target := by
  constructor
  · rintro ⟨x, y, _, obs, low, high⟩ ⟨judge, valid⟩
    have yes := (valid y).2 high.ge
    rw [obs] at yes
    exact low.not_ge ((valid x).1 yes)
  · intro fails
    have ne := fun fixed => fails ((identifiable_iff_fixed cap target).2 fixed)
    obtain ⟨⟨a, ha, low⟩, high⟩ := compatible_endpoints cap target
    refine ⟨⟨enrolled, _, a, ha⟩, ⟨enrolled, target, 0, cap.2.1⟩, Prod.ext rfl low,
      Prod.ext rfl (high.trans low.symm), lt_of_le_of_ne (required_le_score ..) ne, rfl⟩

/-! ## Withdrawal of scaffolding -/

/-- Vanishing aid is necessary and sufficient for the score error to tend to zero
for every independent mastery history. A constant novice witnesses necessity. -/
theorem fading_iff_all_score_errors_vanish (aid : ℕ → Level) :
    Tendsto (fun t => (aid t : ℝ)) atTop (𝓝 0) ↔
      ∀ m : ℕ → Level, Tendsto (fun t => (assistedScore (m t) (aid t) : ℝ) - m t)
        atTop (𝓝 0) := by
  constructor
  · intro fades m
    exact squeeze_zero (fun t => sub_nonneg.mpr (score_bounds (m t) (aid t)).1)
      (fun t => by linarith only [(score_bounds (m t) (aid t)).2]) fades
  · intro h
    simpa only [novice_score, Set.Icc.coe_zero, sub_zero] using h (fun _ => 0)

/-- With fading aid, convergence of submitted outputs and convergence of mastery
to the same specified level are equivalent. -/
theorem faded_score_limit_iff (aid m : ℕ → Level) {limit : ℝ}
    (fades : Tendsto (fun t => (aid t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t => (assistedScore (m t) (aid t) : ℝ)) atTop (𝓝 limit) ↔
      Tendsto (fun t => (m t : ℝ)) atTop (𝓝 limit) := by
  have gap := (fading_iff_all_score_errors_vanish aid).1 fades m
  exact ⟨fun h => by simpa only [sub_sub_cancel, sub_zero] using h.sub gap,
    fun h => by simpa only [sub_add_cancel, zero_add] using gap.add h⟩

/-- For each imperfect learner there is a strictly fading, always positive scaffold.
Every submission overstates mastery, yet their limit recovers it exactly. -/
theorem strictly_fading_witness (m : Level) (imperfect : m < 1) :
    ∃ aid : ℕ → Level, StrictAnti aid ∧ (∀ n, 0 < aid n ∧ m < assistedScore m (aid n)) ∧
      Tendsto (fun n => (aid n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (assistedScore m (aid n) : ℝ)) atTop (𝓝 (m : ℝ)) := by
  let aid (n : ℕ) : Level := ⟨1 / ((n : ℝ) + 1),
    unitInterval.div_mem zero_le_one (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have fades : Tendsto (fun n => (aid n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨aid, ?_, ?_, fades, (faded_score_limit_iff aid (fun _ => m) fades).2 tendsto_const_nhds⟩
  · intro i j lt
    exact one_div_lt_one_div_of_lt (by positivity : 0 < (i : ℝ) + 1)
      (by exact_mod_cast Nat.succ_lt_succ lt)
  · intro n
    have hn : (0 : ℝ) < aid n := by change 0 < 1 / ((n : ℝ) + 1); positivity
    exact ⟨hn, lt_add_of_pos_right _ (mul_pos hn (sub_pos.mpr imperfect))⟩

/-- Unaided performance on the skill tracked by a practice history. -/
def retained (s : FormationState) : Level := ⟨s.enactedHabit, s.habit_bounds⟩

/-- Each factor uses the dose actually consolidated in the state at that encounter. -/
def consolidationFactor (s : FormationState) (w : ℕ → PracticeWindow) (n : ℕ) : ℕ :=
  ∏ t ∈ Finset.range n, ((w t).consolidated (formationRun s w t) + 1)

private theorem score_deficit (m a : Level) :
    1 - (assistedScore m a : ℝ) = (1 - (m : ℝ)) * (1 - (a : ℝ)) := by
  change 1 - (_ + _ * _) = _
  ring

/-- The endpoint output deficit factors into the initial mastery deficit,
the fraction left unaided, and the realized practice history. -/
theorem practice_output_gap (s : FormationState) (w : ℕ → PracticeWindow) (n : ℕ) (aid : Level) :
    1 - (assistedScore (retained (formationRun s w n)) aid : ℝ) =
      (1 - s.enactedHabit) * (1 - (aid : ℝ)) / consolidationFactor s w n := by
  rw [score_deficit]
  change (1 - (formationRun s w n).enactedHabit) * _ = _
  rw [remaining_gap_product]
  unfold consolidationFactor
  ring

/-- Exact budget for withdrawing support while preserving the earlier output.
At initial saturation every withdrawal is possible even without practice. -/
theorem fade_preserves_output_iff (s : FormationState) (w : ℕ → PracticeWindow) (n : ℕ)
    (before after : Level) :
    assistedScore (retained s) before ≤ assistedScore (retained (formationRun s w n)) after ↔
      s.enactedHabit = 1 ∨ 1 - (after : ℝ) ≤ (1 - (before : ℝ)) * consolidationFactor s w n := by
  have pos : (0 : ℝ) < consolidationFactor s w n := Nat.cast_pos.mpr
    (Finset.prod_pos fun _ _ => Nat.zero_lt_succ _)
  change (assistedScore (retained s) before : ℝ) ≤ ↑(assistedScore _ after) ↔ _
  rw [← sub_le_sub_iff_left (a := (1 : ℝ)), practice_output_gap, score_deficit, div_le_iff₀ pos]
  change (1 - s.enactedHabit) * _ ≤ (1 - s.enactedHabit) * _ * _ ↔ _
  by_cases saturated : s.enactedHabit = 1
  · simp [saturated]
  · rw [mul_assoc, mul_le_mul_iff_right₀ (sub_pos.mpr (lt_of_le_of_ne s.habit_bounds.2 saturated))]
    simp [saturated]

/-- A fully mastered learner can lose all support at once with no practice.
Here the numerical fade budget fails strictly even though output is preserved. -/
theorem saturated_withdrawal_witness :
    ∃ s : FormationState, s.enactedHabit = 1 ∧
      assistedScore (retained s) 1 = assistedScore (retained s) 0 ∧
      (1 : ℝ) > (1 - 1) * consolidationFactor s (fun _ => {}) 0 := by
  let s : FormationState := { Witnesses.exposedLearner with
    enactedHabit := 1, habit_bounds := unitInterval.one_mem }
  refine ⟨s, rfl, Subtype.ext ?_, by norm_num⟩
  norm_num [assistedScore, retained, s]

/-- Removing all aid after two supported encounters preserves a former three-quarter
score exactly. The same observable compliance under overload leaves the score at zero.
An intermediate half-aided submission maintains the score on the supported path.
Keeping full AI assistance masks the two outcomes throughout both histories. -/
theorem supported_and_overloaded_fade :
    let s := Witnesses.exposedLearner
    let good := fun _ : ℕ => Witnesses.supportedPractice
    let blocked := fun _ : ℕ => Witnesses.overloadedPractice
    let startAid : Level := ⟨3 / 4, by constructor <;> norm_num⟩
    let nextAid : Level := ⟨1 / 2, by constructor <;> norm_num⟩
    (∀ t, (good t).observedCompliance = (blocked t).observedCompliance) ∧
      (∀ t, assistedScore (retained (formationRun s good t)) 1 =
        assistedScore (retained (formationRun s blocked t)) 1) ∧
      (assistedScore (retained s) startAid : ℝ) = 3 / 4 ∧
      (assistedScore (retained (formationRun s good 1)) nextAid : ℝ) = 3 / 4 ∧
      (assistedScore (retained (formationRun s good 2)) 0 : ℝ) = 3 / 4 ∧
      (assistedScore (retained (formationRun s blocked 2)) 0 : ℝ) = 0 ∧
      (assistedScore (retained (formationRun s good 1)) 0 : ℝ) < 3 / 4 := by
  dsimp only
  obtain ⟨_, _, _, good, blocked, _⟩ := Witnesses.identical_compliance_different_formation
  have dose : Witnesses.supportedPractice.consolidated Witnesses.exposedLearner = 1 := by decide
  have start : Witnesses.exposedLearner.enactedHabit = 0 := rfl
  have first :
      (formationRun Witnesses.exposedLearner (fun _ => Witnesses.supportedPractice) 1).enactedHabit =
        1 / 2 := by
    change (Witnesses.supportedPractice.advance Witnesses.exposedLearner).enactedHabit = _
    norm_num [PracticeWindow.advance_habit, dose, start]
  refine ⟨fun _ => rfl, fun t => Subtype.ext ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [assistedScore]
  · norm_num [assistedScore, retained, start]
  · norm_num [assistedScore, retained, first]
  · simpa only [unaided_score, retained] using good
  · simpa only [unaided_score, retained] using blocked
  · norm_num [unaided_score, retained, first]

/-! ## Assessment validity across skills -/

/-- Untested skills have no observed cutoff. Both cutoffs and aid caps can differ by skill. -/
structure Assessment (Skill : Type*) where
  tested : Set Skill
  cutoff : Skill → Level
  aidCap : Skill → Level

namespace Assessment

variable {Skill : Type*} (d : Assessment Skill)

/-- A profile specifies what the learner can do independently on each skill.
The aid profile specifies how much of the remaining work the tool supplies. -/
def Passes (m aid : Skill → Level) : Prop :=
  ∀ i ∈ d.tested, d.cutoff i ≤ assistedScore (m i) (aid i)

/-- Every admissible passing submission meets the independent targets pointwise. -/
def SoundFor (target : Skill → Level) : Prop :=
  ∀ m aid, aid ≤ d.aidCap → d.Passes m aid → target ≤ m

/-- Every independently qualified learner passes at every admissible aid level. -/
def CompleteFor (target : Skill → Level) : Prop :=
  ∀ m aid, aid ≤ d.aidCap → target ≤ m → d.Passes m aid

/-- The lowest profile compatible with a pass, including zero on untested skills. -/
def passingFloor (i : Skill) : Level := by
  classical
  exact if i ∈ d.tested then requiredMastery (d.aidCap i) (d.cutoff i) else 0

private theorem floor_le_of_pass {m aid : Skill → Level} (allowed : aid ≤ d.aidCap)
    (pass : d.Passes m aid) : d.passingFloor ≤ m := by
  classical
  intro i
  by_cases tested : i ∈ d.tested
  · simpa only [passingFloor, ite_eq_left tested] using
      (requiredMastery_le_iff ..).2 ((pass i tested).trans (score_mono_aid _ (allowed i)))
  · simpa only [passingFloor, ite_eq_right tested] using (show (0 : Level) ≤ m i from (m i).2.1)

private theorem pass_at_cap_of_floor_le {m : Skill → Level} (lower : d.passingFloor ≤ m) :
    d.Passes m d.aidCap := by
  classical
  intro i hi
  apply (requiredMastery_le_iff ..).1
  simpa only [passingFloor, ite_eq_left hi] using lower i

/-- The whole set of potentially passing profiles is the upper interval at the floor.
One single aid profile attains a pass on every skill simultaneously. -/
theorem attainable_pass_iff (m : Skill → Level) :
    (∃ aid, aid ≤ d.aidCap ∧ d.Passes m aid) ↔ d.passingFloor ≤ m :=
  ⟨fun ⟨_, h, p⟩ => d.floor_le_of_pass h p,
   fun h => ⟨d.aidCap, le_rfl, d.pass_at_cap_of_floor_le h⟩⟩

/-- If this design test fails, the floor itself passes with maximal allowed aid. -/
theorem sound_iff (target : Skill → Level) :
    d.SoundFor target ↔ target ≤ d.passingFloor :=
  ⟨fun sound => sound _ _ le_rfl (d.pass_at_cap_of_floor_le le_rfl),
   fun h _ _ allowed pass => h.trans (d.floor_le_of_pass allowed pass)⟩

/-- The minimally qualified profile tested unaided witnesses every failure of completeness. -/
theorem complete_iff (target : Skill → Level) :
    d.CompleteFor target ↔ ∀ i ∈ d.tested, d.cutoff i ≤ target i := by
  constructor
  · intro complete i hi
    have pass := complete target (fun _ => 0) (fun j => (d.aidCap j).2.1) le_rfl i hi
    simpa only [unaided_score] using pass
  · intro h m aid _ qualified i hi
    exact ((h i hi).trans (qualified i)).trans (score_bounds (m i) (aid i)).1

/-- For strictly interior targets on every skill, exact binary certification forces
full coverage, correctly placed cutoffs, and zero residual aid on every skill. -/
theorem exact_interior_iff (target : Skill → Level)
    (interior : ∀ i, 0 < target i ∧ target i < 1) :
    d.SoundFor target ∧ d.CompleteFor target ↔
      d.tested = Set.univ ∧ d.cutoff = target ∧ d.aidCap = fun _ => 0 := by
  classical
  rw [d.sound_iff, d.complete_iff]
  constructor
  · rintro ⟨sound, complete⟩
    have tested (i : Skill) : i ∈ d.tested := by
      by_contra absent
      have bad := sound i
      rw [passingFloor, ite_eq_right absent] at bad
      exact (interior i).1.not_ge bad
    have limits (i : Skill) :
        target i ≤ requiredMastery (d.aidCap i) (d.cutoff i) := by
      simpa only [passingFloor, ite_eq_left (tested i)] using sound i
    have calibrated : d.cutoff = target := funext fun i =>
      le_antisymm (complete i (tested i)) ((limits i).trans (required_le_score ..))
    refine ⟨Set.eq_univ_of_forall tested, calibrated, funext fun i => ?_⟩
    have fixed := le_antisymm (required_le_score (d.aidCap i) (d.cutoff i))
      ((complete i (tested i)).trans (limits i))
    rw [calibrated] at fixed
    rcases (identifiable_iff ..).1 ((identifiable_iff_fixed ..).2 fixed) with hz | hc | ⟨ht, _⟩
    · exact ((interior i).1.ne' hz).elim
    · exact hc
    · exact ((interior i).2.ne ht).elim
  · rintro ⟨allTested, cuts, caps⟩
    refine ⟨fun i => ?_, fun _ _ => by rw [cuts]⟩
    simp only [passingFloor, allTested, Set.mem_univ, ite_true, cuts, caps]
    exact ((identifiable_iff_fixed 0 (target i)).1
      ((identifiable_iff ..).2 (Or.inr (Or.inl rfl)))).ge

/-- A zero target may be omitted. A perfect target tolerates strictly subunit aid.
Both exceptions coexist in an exact assessment with passing and failing learners. -/
theorem boundary_design_witness :
    let target := fun b : Bool => if b then (1 : Level) else 0
    let half : Level := ⟨1 / 2, by constructor <;> norm_num⟩
    let exam : Assessment Bool := ⟨{true}, fun _ => 1, fun _ => half⟩
    exam.SoundFor target ∧ exam.CompleteFor target ∧ false ∉ exam.tested ∧
      0 < exam.aidCap true ∧ exam.Passes target (fun _ => 0) ∧
      ¬ exam.Passes (fun _ => 0) exam.aidCap := by
  dsimp only
  let half : Level := ⟨1 / 2, by constructor <;> norm_num⟩
  let exam : Assessment Bool := ⟨{true}, fun _ => 1, fun _ => half⟩
  let target := fun b : Bool => if b then (1 : Level) else 0
  have fixed : requiredMastery half 1 = 1 := (identifiable_iff_fixed ..).1
    ((identifiable_iff ..).2 (Or.inr (Or.inr ⟨rfl, by change (1 / 2 : ℝ) < 1; norm_num⟩)))
  have sound : exam.SoundFor target := by
    rw [sound_iff]
    intro i
    cases i
    · exact (exam.passingFloor false).2.1
    · simp [passingFloor, exam, target, fixed]
  have complete : exam.CompleteFor target := (exam.complete_iff _).2 (by
    intro i hi
    obtain rfl : i = true := hi
    exact le_rfl)
  refine ⟨sound, complete, by decide, show (0 : ℝ) < 1 / 2 by norm_num,
    complete target _ (fun _ => half.2.1) le_rfl, ?_⟩
  intro pass
  have bad := pass true (Set.mem_singleton true)
  rw [novice_score] at bad
  change (1 : ℝ) ≤ 1 / 2 at bad
  norm_num at bad

/-- A harder skill can supply evidence about an easier prerequisite when independent
profiles are antitone in difficulty. The supremum also covers infinite skill families. -/
def prerequisiteFloor [Preorder Skill] (i : Skill) : Level :=
  ⨆ (j : Skill) (_ : i ≤ j), d.passingFloor j

/-- This is the least antitone profile capable of a pass. In particular the worst
case respecting the transfer assumption is itself an admissible learner. -/
theorem prerequisiteFloor_spec [Preorder Skill] :
    Antitone d.prerequisiteFloor ∧ d.Passes d.prerequisiteFloor d.aidCap ∧
      ∀ m aid, Antitone m → aid ≤ d.aidCap → d.Passes m aid → d.prerequisiteFloor ≤ m := by
  refine ⟨fun _ _ hij => iSup₂_le fun k hjk => le_iSup₂_of_le k (hij.trans hjk) le_rfl,
    d.pass_at_cap_of_floor_le (fun i => le_iSup₂_of_le i le_rfl le_rfl), ?_⟩
  intro m aid ordered allowed pass i
  exact iSup₂_le fun j hij => (d.floor_le_of_pass allowed pass j).trans (ordered hij)

/-- Exact soundness criterion under the stated prerequisite relation. -/
theorem sound_with_prerequisites_iff [Preorder Skill] (target : Skill → Level) :
    (∀ m aid, Antitone m → aid ≤ d.aidCap → d.Passes m aid → target ≤ m) ↔
      target ≤ d.prerequisiteFloor := by
  obtain ⟨ordered, pass, least⟩ := d.prerequisiteFloor_spec
  exact ⟨fun h => h _ _ ordered le_rfl pass,
    fun h m aid hm ha hp => h.trans (least m aid hm ha hp)⟩

/-- Testing only the harder of two tasks certifies both under prerequisite transfer.
Without transfer a learner can pass at the same tested score while missing the easier task. -/
theorem harder_task_witness (target : Level) (positive : 0 < target) :
    let exam : Assessment Bool := ⟨{true}, fun _ => target, fun _ => 0⟩
    let qualified := fun _ : Bool => target
    let specialist := fun b : Bool => if b then target else 0
    exam.Passes qualified (fun _ => 0) ∧ exam.Passes specialist (fun _ => 0) ∧
      ¬ qualified ≤ specialist ∧
      (∀ m aid, Antitone m → aid ≤ exam.aidCap → exam.Passes m aid → qualified ≤ m) := by
  dsimp only
  have pass {m : Bool → Level} (h : m true = target) :
      (Assessment.mk {true} (fun _ => target) (fun _ => 0)).Passes m (fun _ => 0) := by
    intro i hi
    obtain rfl : i = true := hi
    simp only [unaided_score, h, le_refl]
  refine ⟨pass rfl, pass rfl, fun h => positive.not_ge (h false), ?_⟩
  intro m aid ordered allowed hp i
  have hz : aid true = 0 := le_antisymm (allowed true) (aid true).2.1
  have high := hp true (Set.mem_singleton true)
  rw [hz, unaided_score] at high
  exact high.trans (ordered (show i ≤ true from le_top))

/-- A cap of one half permits a sound three-quarter cutoff for a half-mastery goal.
The same qualified learner passes with the permitted help and fails upon its withdrawal. -/
theorem calibrated_cutoff_false_negative :
    let half : Level := ⟨1 / 2, by constructor <;> norm_num⟩
    let goal := fun _ : Unit => half
    let exam : Assessment Unit := ⟨Set.univ, fun _ => assistedScore half half, goal⟩
    (exam.cutoff () : ℝ) = 3 / 4 ∧ exam.SoundFor goal ∧
      exam.Passes goal goal ∧ ¬ exam.Passes goal (fun _ => 0) := by
  dsimp only
  refine ⟨by norm_num [assistedScore], ?_, fun _ _ => le_rfl, ?_⟩
  · intro m aid allowed pass i
    have above := (pass i (Set.mem_univ i)).trans (score_mono_aid _ (allowed i))
    change (1 / 2 : ℝ) + 1 / 2 * (1 - 1 / 2) ≤ (m i : ℝ) + 1 / 2 * (1 - m i) at above
    change (1 / 2 : ℝ) ≤ m i
    linarith
  · intro pass
    have h := pass () (Set.mem_univ ())
    norm_num [assistedScore] at h

end Assessment

end

end DDF.Extensions.PedagogyAndAuthenticMastery
