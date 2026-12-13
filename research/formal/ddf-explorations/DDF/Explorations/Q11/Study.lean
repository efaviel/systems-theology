import DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
import Lean.Util.CollectAxioms

/-!
# Q11. How fast can an angel travel, and what slows one down?

Luke 10:17-20 reports Satan's fall like lightning. Daniel 10:5-21 reports
first-day hearing, twenty-one days of opposition and Michael's aid. Could
spiritual beings have a distinct causal geometry in which distance,
opposition, authorization and access all matter?

## Reading the events

My best answer is that the messenger can be ready to serve while the
mission is still contested. Being heard, being sent, getting through and
being able to receive the message are four different things. In Daniel the
speaker names an opponent and an ally. He anticipates renewed conflict
after speaking (10:20-21). Help could free one messenger for delivery while
a costly engagement continues. No change in the messenger's speed or total
defeat of the opponent is required. Daniel himself needs strengthening to
answer (10:15-19). His companions flee in fear without seeing his vision
(10:7). Even nearby people need not have the same access to an event.

Luke places the fall between the disciples' report of subjection in Jesus'
name and his teaching about delegated authority and where to find joy.
A sudden visible fall and a decisive loss of standing are live readings.
Daniel 10:6 also uses lightning for the appearance of a face. Neither
comparison supplies a flight distance, clock interval or species speed.
Daniel's three weeks of mourning and the stated duration of resistance
invite comparison. Their overlap with movement, the exact departure and
the interval to comprehension are unspecified. The speaker's identity and
the relation of the several figures need not be settled to ask about delay.
A visionary disclosure of a conflict over peoples can carry this meaning
without providing a literal map of a second space.

## A systems theology hypothesis and a way to detect it

Take the messenger's possible actions as a directed network. Only available
ordinary legs appear, each with a nonnegative travel time. One authorized
crossing can require the messenger and a relieving ally to be ready together.
The crossing itself takes zero time. The release time r is the earliest
clearance, measured from a fixed departure on one comparison clock. This
models relief or access. Assigning that role to Michael and translating
between clocks both require interpretation. Ordinary legs stay available during the
conflict. The model allows arbitrary finite detours and repeated crossings.

The deadline theorem reduces every successful route to an ordinary bypass
or a route needing only one crossing. When the shortest ordinary bypass B,
approach P and remaining trip Q exist, earliest completion is

    min B (max P r + Q).

This is an attained bound. Delay on a contested route cannot force an
earliest traveler to lose more than the cost of going around. If opposition
begins on reaching the crossing, twenty-one days cost exactly the lesser of
21 and the positive part of B - (P + Q). Parallel travel can absorb some or
all of a confrontation that starts earlier. A long delay needs an expensive
or unavailable alternative, or some additional reason for staying.

At the interface with flat physical spacetime, suppose a record requires
both completion and a fresh bit delivered by a rule sequential in every
inertial frame. DDF then gives a second, independent floor D, the endpoint
separation in units c = 1. The earliest possible report threshold becomes

    max D (min B (max P r + Q)),

with positive elapsed time, an eligible witness and a report that can
distinguish presence from absence. One and the same DDF light-cone rule
attains the possibility region across every trial. This tests a new physical
influence. The messenger's own route need not have physical coordinates. The fixed
schedule is independent of the input bit. If clearance itself carries new
information it needs its own locality analysis. These are explicit bridge
premises. The vision does not establish them. No assertion about divine
hearing as a physical relay is involved.

A useful inverse result survives both the bypass and the physical floor.
Vary only the release time in otherwise matched cases. If three report
thresholds increase strictly, the middle threshold minus its release time
identifies Q exactly, even without knowing the floor or the bypass. The
gain formula below also predicts when earlier help is invisible. A concrete
network shows a six-unit gain in completion and no change in first possible
public reporting at a distant endpoint. A closer endpoint reveals the gain.
One cannot infer ineffectual help from an unchanged report.

There is a speed test if a proposed physical final leg has known length d
and at most W units of other waiting. Calling the middle difference L, a
positive speed v fits exactly when (L - W) v ≤ d ≤ L v for d ≥ 0. Thus for
0 ≤ W < L and d > 0 the range is d/L to d/(L - W). Knowledge of the
endpoints and a limit on waiting do real work in this inference.

A real test would need independent times of clearance, travel endpoints,
stable permissions and first availability rather than eventual testimony.
Repeated strict rises with unequal inferred Q on overlapping triples would
reject this fixed single-crossing model. No such series is supplied here.
Additional contested crossings, changing routes or a changing receiver
could break the prediction. The account supports taking resistance and
assistance seriously. It gives no calibrated speed, proof of a second
metric, universal twenty-one-day rule or measure of a petitioner's faith.

## Sources checked

* Luke 10:17-20, KJV
  https://www.biblegateway.com/passage/?search=Luke+10%3A17-20&version=KJV
* Daniel 10:2-21, NABRE
  https://bible.usccb.org/bible/daniel/10
* DDF.UnifiedReality.QuantumAndRelativity.CausalAccess, especially possible_relay_iff,
  universal_gate_test and unspecified_distance. The last result already
  allows every positive speed when distance and waiting are unmeasured.
  QuantumAndRelativity.ThreePlusOneRelativityAndHorizons supplies causalFuture31_iff.
-/

namespace DDF.Explorations.Q11

open DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
open DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons

noncomputable section

variable {V : Type*}

/-- The leg relation lists ordinary, available moves. The disputed crossing
has a separate authorization and a time at which passage becomes possible. -/
structure Mission (V : Type*) where
  leg : V → V → ℝ → Prop
  nonneg : ∀ {a b d}, leg a b d → 0 ≤ d
  start : V
  goal : V
  entry : V
  exit : V
  authorized : Prop

/-- Ordinary travel without using the special crossing. -/
inductive Walk (M : Mission V) (a : V) : V → ℝ → Prop where
  | stay : Walk M a a 0
  | step {x y t d} : Walk M a x t → M.leg x y d → Walk M a y (t + d)

/-- A finite journey may use the same crossing any number of times.
The clock starts at departure. A late traveler finds the crossing open. -/
inductive Visit (M : Mission V) (r : ℝ) : V → ℝ → Prop where
  | depart : Visit M r M.start 0
  | move {x y t d} : Visit M r x t → M.leg x y d → Visit M r y (t + d)
  | cross {t} : Visit M r M.entry t → M.authorized → Visit M r M.exit (max t r)

variable {M : Mission V} {a b : V} {t d r T B P Q : ℝ}

theorem Walk.nonneg (w : Walk M a b t) : 0 ≤ t := by
  induction w with
  | stay => exact le_rfl
  | step _ edge ih => exact add_nonneg ih (M.nonneg edge)

theorem Visit.append (arr : Visit M r a t) (w : Walk M a b d) :
    Visit M r b (t + d) := by
  induction w with
  | stay => simpa using arr
  | step _ edge ih => simpa only [add_assoc] using Visit.move ih edge

/-- Removing the loop between two crossings cannot postpone arrival.
This statement needs no shortest-path or finiteness assumptions on the graph. -/
theorem reduce_crossings (arr : Visit M r b t) :
    Walk M M.start b t ∨
    M.authorized ∧ ∃ p q, Walk M M.start M.entry p ∧ Walk M M.exit b q ∧
      max p r + q ≤ t := by
  induction arr with
  | depart => exact .inl .stay
  | @move x y u c _ edge ih =>
    rcases ih with w | ⟨ok, p, q, first, last, bound⟩
    · exact .inl (.step w edge)
    · exact .inr ⟨ok, p, q + c, first, .step last edge, by linarith⟩
  | @cross u _ ok ih =>
    right
    rcases ih with w | ⟨_, p, q, first, last, bound⟩
    · exact ⟨ok, u, 0, w, .stay, by simp⟩
    · refine ⟨ok, p, 0, first, .stay, ?_⟩
      rw [add_zero]
      exact le_trans (by linarith [last.nonneg] : max p r ≤ u) (le_max_left _ _)

def ReachBy (M : Mission V) (r T : ℝ) : Prop :=
  ∃ t, Visit M r M.goal t ∧ t ≤ T

/-- Exact even for missing routes or an unattained infimum. -/
theorem deadline_iff :
    ReachBy M r T ↔
    (∃ d, Walk M M.start M.goal d ∧ d ≤ T) ∨
    M.authorized ∧ ∃ p q, Walk M M.start M.entry p ∧ Walk M M.exit M.goal q ∧
      max p r + q ≤ T := by
  constructor
  · rintro ⟨t, arr, onTime⟩
    rcases reduce_crossings arr with w | ⟨ok, p, q, first, last, bound⟩
    · exact .inl ⟨t, w, onTime⟩
    · exact .inr ⟨ok, p, q, first, last, bound.trans onTime⟩
  · rintro (⟨d, w, bound⟩ | ⟨ok, p, q, first, last, bound⟩)
    · exact ⟨d, by simpa using (Visit.depart (M := M) (r := r)).append w, bound⟩
    · have atGate : Visit M r M.entry p := by
        simpa using (Visit.depart (M := M) (r := r)).append first
      exact ⟨_, (atGate.cross ok).append last, bound⟩

def Shortest (M : Mission V) (a b : V) (d : ℝ) : Prop :=
  Walk M a b d ∧ ∀ t, Walk M a b t → d ≤ t

structure Distances (M : Mission V) (B P Q : ℝ) : Prop where
  bypass : Shortest M M.start M.goal B
  approach : Shortest M M.start M.entry P
  finish : Shortest M M.exit M.goal Q

/-- Early relief cannot make an unauthorized route available. -/
theorem denied_iff (denied : ¬ M.authorized) (bypass : Shortest M M.start M.goal B) :
    ReachBy M r T ↔ B ≤ T := by
  rw [deadline_iff]
  constructor
  · rintro (⟨d, w, bound⟩ | ⟨ok, _⟩)
    · exact (bypass.2 d w).trans bound
    · exact (denied ok).elim
  · exact fun h => .inl ⟨B, bypass.1, h⟩

def earliest (B P Q r : ℝ) : ℝ := min B (max P r + Q)

/-- Each of the two bounds comes with an actual journey when it wins. -/
theorem earliest_iff (ok : M.authorized) (m : Distances M B P Q) :
    ReachBy M r T ↔ earliest B P Q r ≤ T := by
  rw [deadline_iff, earliest, min_le_iff]
  constructor
  · rintro (⟨d, w, bound⟩ | ⟨_, p, q, first, last, bound⟩)
    · exact .inl ((m.bypass.2 _ w).trans bound)
    · exact .inr ((add_le_add (max_le_max (m.approach.2 _ first) le_rfl)
        (m.finish.2 _ last)).trans bound)
  · rintro (h | h)
    · exact .inl ⟨B, m.bypass.1, h⟩
    · exact .inr ⟨ok, P, Q, m.approach.1, m.finish.1, h⟩

/-- If conflict starts exactly at the crossing, even a long confrontation
can cost no more than the extra travel time of the best alternative. -/
theorem synchronized_conflict (B P Q duration : ℝ) (h : 0 ≤ duration) :
    earliest B P Q (P + duration) - earliest B P Q P =
      min duration (max 0 (B - (P + Q))) := by
  unfold earliest
  rw [max_eq_right (by linarith : P ≤ P + duration), max_self]
  rcases le_total B (P + Q) with hb | hb
  · rw [min_eq_left (by linarith : B ≤ P + duration + Q), min_eq_left hb,
      max_eq_left (by linarith : B - (P + Q) ≤ 0), min_eq_right h, sub_self]
  · rw [min_eq_right hb, max_eq_right (sub_nonneg.mpr hb)]
    rcases le_total B (P + duration + Q) with hc | hc
    · rw [min_eq_left hc, min_eq_right (by linarith : B - (P + Q) ≤ duration)]
    · rw [min_eq_right hc, min_eq_left (by linarith : duration ≤ B - (P + Q))]
      ring

/-! ## From a journey to a report -/

/-- The schedule runs independently of the bit carried in the history.
The origin of the comparison clock is held fixed under interventions. -/
def record (M : Mission V) (origin r : ℝ) (channel : Plan31) : Plan31 :=
  fun H e => ReachBy M r (e.1 - origin) ∧ channel H e

def witness (eligible : Prop) (physical : Plan31) : Plan31 :=
  fun H e => eligible ∧ physical H e

/-- Could varying just p change the report at e? The coding of observed
presence or absence is fixed. Constant or lossy testimony is allowed. -/
def ChangesReport {A : Type*} (say : Prop → A) (view : Plan31) (p e : Event31) : Prop :=
  ∃ H K : Set Event31, (∀ q, q ≠ p → (q ∈ H ↔ q ∈ K)) ∧ say (view H e) ≠ say (view K e)

variable {A : Type*} {say : Prop → A} {eligible : Prop} {p e : Event31}

theorem changes_report_iff (view : Plan31) :
    ChangesReport say view p e ↔ say True ≠ say False ∧ Influences31 view p e := by
  constructor
  · rintro ⟨H, K, agree, diff⟩
    by_cases h : view H e <;> by_cases k : view K e
    · simp [h, k] at diff
    · exact ⟨by simpa [h, k] using diff, H, K, agree, h, k⟩
    · exact ⟨by simpa [h, k] using Ne.symm diff, K, H,
        fun q ne => (agree q ne).symm, k, h⟩
    · simp [h, k] at diff
  · rintro ⟨distinct, H, K, agree, yes, no⟩
    exact ⟨H, K, agree, by simpa [yes, no] using distinct⟩

theorem witness_record_iff (channel : Plan31) :
    Influences31 (witness eligible (record M p.1 r channel)) p e ↔
      eligible ∧ ReachBy M r (e.1 - p.1) ∧ Influences31 channel p e := by
  constructor
  · rintro ⟨H, K, agree, ⟨seen, doneBy, yes⟩, no⟩
    exact ⟨seen, doneBy, H, K, agree, yes, fun hit => no ⟨seen, doneBy, hit⟩⟩
  · rintro ⟨seen, doneBy, H, K, agree, yes, no⟩
    exact ⟨H, K, agree, ⟨seen, doneBy, yes⟩, fun hit => no hit.2.2⟩

/-- Existence of an admissible physical channel. This makes a possibility
claim only, without identifying the channel or assuming that anyone spoke. -/
def CanReport (M : Mission V) (r : ℝ) (eligible : Prop) (say : Prop → A)
    (p e : Event31) : Prop :=
  ∃ channel : Plan31, (∀ f, SequentialIn31 f channel) ∧
    ChangesReport say (witness eligible (record M p.1 r channel)) p e

/-- A single fixed channel realizes the full possibility region, simultaneously
for all release schedules, missions, eligible witnesses and spacetime endpoints.
There is no need to change the transfer rule between trials. -/
theorem common_channel :
    CanReport M r eligible say p e ↔
      ChangesReport say
        (witness eligible (record M p.1 r (petitionPlan31 CausalFuture31))) p e := by
  constructor
  · rintro ⟨channel, seq, hit⟩
    rw [changes_report_iff, witness_record_iff] at hit ⊢
    obtain ⟨distinct, seen, arrived, influence⟩ := hit
    exact ⟨distinct, seen, arrived, (light_cone_3d_exact.2.2 p e).mpr
      ((possible_relay_iff p e).mp ⟨channel, seq, influence⟩)⟩
  · exact fun hit => ⟨_, light_cone_3d_exact.2.1, hit⟩

/-- Two independently required processes can proceed concurrently. -/
def exposed (B P Q D r : ℝ) : ℝ := max D (earliest B P Q r)

/-- DDF supplies the cone for the new physical bit. No locality constraint
has been imposed on a leg of the hidden network. The converse constructs
an admissible channel as well as a journey by the stated deadline. -/
theorem possible_report_iff (ok : M.authorized) (m : Distances M B P Q) :
    CanReport M r eligible say p e ↔
    say True ≠ say False ∧ eligible ∧ p.1 < e.1 ∧
      exposed B P Q ‖e.2 - p.2‖ r ≤ e.1 - p.1 := by
  rw [common_channel, changes_report_iff, witness_record_iff,
    light_cone_3d_exact.2.2 p e, causalFuture31_iff, earliest_iff ok m, exposed, max_le_iff]
  exact ⟨fun ⟨a, b, c, d, f⟩ => ⟨a, b, d, f, c⟩, fun ⟨a, b, d, f, c⟩ => ⟨a, b, c, d, f⟩⟩

/-! ## What earlier help changes and what a series of trials can identify -/

/-- First possible threshold if the crossing is already available. -/
def floorTime (B P Q D : ℝ) : ℝ := max D (min B (P + Q))

private theorem clip_form (B P Q D r : ℝ) :
    exposed B P Q D r = max (floorTime B P Q D) (min (r + Q) B) := by
  unfold exposed earliest floorTime
  have distribute : max P r + Q = max (P + Q) (r + Q) := by
    rcases le_total P r with h | h
    · rw [max_eq_right h, max_eq_right (by linarith : P + Q ≤ r + Q)]
    · rw [max_eq_left h, max_eq_left (by linarith : r + Q ≤ P + Q)]
  rw [distribute, min_max_distrib_left, ← max_assoc, min_comm B (r + Q)]

private theorem clipped_gain (L U x y : ℝ) (h : x ≤ y) :
    max L (min y U) - max L (min x U) = max 0 (min y U - max L x) := by
  rcases le_total U x with hu | hu
  · rw [min_eq_right (hu.trans h), min_eq_right hu, sub_self,
      max_eq_left (sub_nonpos.mpr (hu.trans (le_max_right L x)))]
  · rw [min_eq_left hu]
    rcases le_total (min y U) L with hl | hl
    · have hx := (le_min h hu).trans hl
      rw [max_eq_left hl, max_eq_left hx, sub_self, max_eq_left (sub_nonpos.mpr hl)]
    · rw [max_eq_right hl, max_eq_right (sub_nonneg.mpr (max_le hl (le_min h hu)))]

/-- Advancing clearance from r to u saves exactly the length of the part
of [u + Q, r + Q] above the floor and below the ordinary bypass time. -/
theorem help_gain (B P Q D u r : ℝ) (h : u ≤ r) :
    exposed B P Q D r - exposed B P Q D u =
      max 0 (min (r + Q) B - max (floorTime B P Q D) (u + Q)) := by
  rw [clip_form, clip_form]
  exact clipped_gain _ _ _ _ (by linarith)

theorem help_visible_iff (B P Q D u r : ℝ) (h : u ≤ r) :
    exposed B P Q D u < exposed B P Q D r ↔
      max (floorTime B P Q D) (u + Q) < min (r + Q) B := by
  rw [← sub_pos, help_gain B P Q D u r h]
  simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos]

/-- The two strict changes exclude both plateaus at the middle reading.
No prior knowledge of B, P or D is needed to recover the final travel time. -/
theorem three_thresholds_identify_finish {B P Q D u r s : ℝ}
    (left : exposed B P Q D u < exposed B P Q D r)
    (right : exposed B P Q D r < exposed B P Q D s) :
    exposed B P Q D r - r = Q := by
  rw [clip_form, clip_form] at left right
  rw [clip_form]
  have above := lt_of_le_of_lt (le_max_left _ _) left
  have openFloor := (lt_max_iff.mp above).resolve_left (lt_irrefl _)
  have below : r + Q ≤ B := by
    by_contra! out
    rw [min_eq_right out.le] at right
    exact not_lt_of_ge (max_le_max le_rfl (min_le_right _ _)) right
  rw [max_eq_right openFloor.le, min_eq_left below]
  ring

/-- With an independently known distance d for the last leg and a ceiling
W on its other waits, the middle reading yields a sharp two-sided test
for a proposed constant speed v. The two inequalities are also sufficient. -/
theorem calibrated_speed_band {B P Q D u r s d W v : ℝ}
    (left : exposed B P Q D u < exposed B P Q D r)
    (right : exposed B P Q D r < exposed B P Q D s) (hv : 0 < v) :
    (0 ≤ d ∧ ∃ w : ℝ, 0 ≤ w ∧ w ≤ W ∧ Q = d / v + w) ↔
    0 ≤ d ∧ d ≤ (exposed B P Q D r - r) * v ∧
      (exposed B P Q D r - r - W) * v ≤ d := by
  rw [three_thresholds_identify_finish left right]
  constructor
  · rintro ⟨hd, w, hw, capped, eq⟩
    exact ⟨hd, (div_le_iff₀ hv).mp (by linarith), (le_div_iff₀ hv).mp (by linarith)⟩
  · rintro ⟨hd, upper, lower⟩
    exact ⟨hd, Q - d / v, sub_nonneg.mpr ((div_le_iff₀ hv).mpr upper),
      by linarith [(le_div_iff₀ hv).mpr lower], by ring⟩

/-- Even the entire clearance curve is unchanged under alternative positive
speeds if unmeasured distance and waiting within the final leg can vary. -/
theorem entire_curve_same {Q v : ℝ} (hQ : 0 < Q) (hv : 0 < v) :
    ∃ d w : ℝ, 0 < d ∧ 0 < w ∧ Q = d / v + w ∧
      ∀ B P D r, exposed B P Q D r = exposed B P (d / v + w) D r := by
  obtain ⟨d, w, hd, hw, eq⟩ := unspecified_distance hQ hv
  exact ⟨d, w, hd, hw, eq, fun _ _ _ _ => by rw [eq]⟩

/-! ## One directed geometry, two physical projections

The numbers here are illustrative. The abstract line measures unimpeded
travel time. A relief at 23 follows two units of approach and twenty-one of
resistance. In the comparison case relief would come at 40, after the
ordinary route could already have finished. -/

def line (permit : Prop) : Mission ℝ where
  leg a b d := a ≤ b ∧ d = b - a
  nonneg := by rintro a b d ⟨h, rfl⟩; exact sub_nonneg.mpr h
  start := 0
  goal := 30
  entry := 2
  exit := 29
  authorized := permit

private theorem line_length {permit : Prop} {x y t : ℝ} (w : Walk (line permit) x y t) :
    t = y - x := by
  induction w with
  | stay => ring
  | step _ edge ih => rw [ih, edge.2]; ring

private theorem line_shortest (permit : Prop) (x y : ℝ) (h : x ≤ y) :
    Shortest (line permit) x y (y - x) := by
  constructor
  · simpa only [zero_add] using
      (Walk.step (Walk.stay (M := line permit) (a := x))
        (show (line permit).leg x y (y - x) from ⟨h, rfl⟩))
  · exact fun _ w => (line_length w).ge

theorem line_distances (permit : Prop) : Distances (line permit) 30 2 1 := by
  constructor
  · change Shortest (line permit) 0 30 30
    simpa using line_shortest permit 0 30 (by norm_num)
  · change Shortest (line permit) 0 2 2
    simpa using line_shortest permit 0 2 (by norm_num)
  · change Shortest (line permit) 29 30 1
    have h := line_shortest permit 29 30 (by norm_num)
    norm_num at h
    exact h

/-- Relative to the origin, an event at physical separation D for D ≥ 0. -/
def notice (t D : ℝ) : Event31 := (t, D • rest31.val.1)

private theorem line_report (r t D : ℝ) (hd : 0 ≤ D) :
    CanReport (line True) r True (id : Prop → Prop) 0 (notice t D) ↔
      0 < t ∧ exposed 30 2 1 D r ≤ t := by
  rw [possible_report_iff (show (line True).authorized from trivial) (line_distances True)]
  simp [notice, norm_smul, rest31.property.1, Real.norm_eq_abs, abs_of_nonneg hd]

/-- Help advances the attainable completion time by six. With no permission,
even immediate help does not suffice. A public report can discriminate the
two schedules at separation four, while at thirty every deadline agrees. -/
theorem help_can_be_hidden :
    (∀ T, ReachBy (line True) 23 T ↔ 24 ≤ T) ∧
    (∀ T, ReachBy (line True) 40 T ↔ 30 ≤ T) ∧
    (∀ T, ReachBy (line False) 0 T ↔ 30 ≤ T) ∧
    CanReport (line True) 23 True (id : Prop → Prop) 0 (notice 24 4) ∧
    ¬ CanReport (line True) 40 True (id : Prop → Prop) 0 (notice 24 4) ∧
    (∀ t, CanReport (line True) 23 True (id : Prop → Prop) 0 (notice t 30) ↔
      CanReport (line True) 40 True (id : Prop → Prop) 0 (notice t 30)) := by
  have ok : (line True).authorized := trivial
  refine ⟨?_, ?_, fun _ => denied_iff (M := line False) (fun h => h)
    (line_distances False).bypass, ?_, ?_, ?_⟩
  · intro T
    rw [earliest_iff ok (line_distances True)]
    norm_num [earliest]
  · intro T
    rw [earliest_iff ok (line_distances True)]
    norm_num [earliest]
  · rw [line_report _ _ _ (by norm_num)]
    norm_num [exposed, earliest]
  · rw [line_report _ _ _ (by norm_num)]
    norm_num [exposed, earliest]
  · intro t
    rw [line_report _ _ _ (by norm_num), line_report _ _ _ (by norm_num)]
    norm_num [exposed, earliest]

end

end DDF.Explorations.Q11

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
