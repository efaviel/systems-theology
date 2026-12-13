import DDF.UnifiedReality.MetaphysicsAndTheology.RelativityEternityIncarnationAndRivals

/-!
# Q16. Could the Son infer the hour by watching his own acts?

In Mark 13:32, could Jesus through his human consciousness have accidentally
discovered the date of his own return from his divinely informed decisions?
What boundary permits unity of person and genuine limitations of human knowledge
despite adaptive self-observation, visible actions and indirect clues? How does
ignorance of the exact day or hour differ from learning nothing about it?

## Answer

It could happen in a model of one person with two complete natures. On a
truthful reading of the Son's denial as human ignorance, it had not happened
by the time he spoke. The difference is what his human experience could
distinguish. The same Son can know whom to help and what to do now while
more than one date fits everything he has consciously received, done, seen
and remembered. An obedient act can carry real guidance without carrying a
recoverable timetable. Yet the *moment at which the guidance changes* can
give the timetable away, even to someone who never tried to find it.

Mark 13:24-37 places a lesson about recognizing nearness beside the denial of
exact knowledge, then gives each servant work and calls everyone to watch.
Luke 2:46-52 depicts real human learning. Acts 1:6-8 restricts the disciples'
access. It does not say what the risen Son knew. Taking the denial in Mark as
genuine human ignorance at the time of speaking is an interpretive premise.
The two-natures reading also owes an account of the Father's exclusive
knowledge in the saying. The mathematics cannot settle that reading against
a commissioned-agent reading, identify the relation of the temple's fall to
the return, or decide whether later disclosure occurred.

## The missing bridge and a test

DDF's one_bearer_two_readouts gives a temporal carrier projecting onto the
entire world. If every mathematical projection counted as conscious access,
any date assigned to that world would already be recoverable. Meanwhile the
finite human stock of numbered facts leaves unspecified which facts are
missing. The distinction between a state and the part of it consciously
available matters even before any inference from actions. We derive the
indistinguishable pair assumed in DDF's countdown_needs_both_respects under
one explicit rule for access.

Suppose a visible preparation stage says how many calendar weeks separate
today and the event. A person can learn the week and still miss the day,
even after adaptive observation and feedback. Now let the stage count whole
weeks remaining from the present hour. Each single reading still leaves
different days possible. But if k weeks show at hour t and the count drops at
t + 1, the event is at t + 168k. A fixed schedule identifies every possible
hour exactly when it samples every hourly phase of a week. Even two readings
that each exclude no date can jointly identify one if they share an unknown
offset. No claim about probabilities follows from the surviving possibilities.

The ideal observer knows the rule and keeps the whole visible history.
Identification measures available evidence. Actual understanding requires a
further cognitive premise. The budget result allows repeatable contexts with
world-dependent responses. The separate feedback result allows the acts to
depend on previous experience. On a finite world set, enduring ignorance in
the first model requires one different-date world matching all observations.
With unbounded delays even two dates can evade that requirement.

These clock rules are tests of a proposed explanation. Scripture supplies
neither rule. To challenge the protected example, exhibit a visible decision,
reason, delay or consequence that distinguishes its surviving dates and show
why its calibration would be humanly available. A next test would restrict
observations to a chronological ministry history with independently justified
timing bounds and background knowledge, including that the return is future.

The primary texts are in the USCCB edition of the NABRE.
* https://bible.usccb.org/bible/mark/13
* https://bible.usccb.org/bible/luke/2
* https://bible.usccb.org/bible/acts/1
-/

namespace DDF.Explorations.Q16

section DDFBridge

open DDF.Theology.IncarnationTwoNaturesLogicalConsistency
open DDF.Theology.ClassicalAttributesCoherence
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.UnifiedReality.QuantumAndRelativity.RelativisticProvidenceAndEternity
open DDF.UnifiedReality.MetaphysicsAndTheology.RelativityEternityIncarnationAndRivals

/-- The existing witness has a finite growing human profile and a temporal
carrier containing the whole world. A mathematical projection of that carrier
is not, by itself, a cognitive operation available to the bearer. -/
theorem raw_state_decodes_every_date {W Move T : Type*} [LinearOrder T]
    (A : Agency W Move) (I : KripkeFrame W) (delay : ℕ)
    (power : ∀ w, A.OmnipotentAt w) (knowledge : ∀ w, OmniscientAt I w)
    {s t : T} (later : s < t) :
    ∃ M : TemporalEternity A I T (W × T),
      (incarnation delay).Realizes .christ ∧
      (incarnation delay).HasVia .christ .human FiniteGrowth ∧
      (∀ w, KnowsNow (M.life.stateAt w)) ∧
      ∀ date : W → ℤ, ∃ read : W × T → ℤ, ∀ w u, read (M.life.stateAt w u) = date w := by
  obtain ⟨_, M, facts⟩ := one_bearer_two_readouts A I delay power knowledge later
  have subject := (chalcedonian_logical_consistency delay).2.1
  refine ⟨M, subject, ((incarnation delay).qualified_predications subject).2.2.1,
    fun w => ?_, fun date => ⟨fun x => date x.1, fun w u => ?_⟩⟩
  · obtain ⟨_, _, _, _, _, _, _, now, _⟩ := facts w
    exact now
  · obtain ⟨_, _, _, _, world, _⟩ := facts w
    exact congrArg date (world u).2

end DDFBridge

/-! ## A record, human access to it, and a later report -/

variable {W Q R O D V : Type*}

/-- The world includes the true date and any other relevant circumstances.
Each context elicits a record. Its accessible part can include the observed
act itself, reasons, effects, delay, silence, or any combination of them. -/
structure Channel (W Q R O : Type*) where
  record : W → Q → R
  access : R → O

def Channel.seen (c : Channel W Q R O) (w : W) (q : Q) : O := c.access (c.record w q)

/-- Local identification at the actual world. A lucky guess has no force here.
This is an upper bound on what an ideal reasoner could infer from the view. -/
def Identifies (date : W → D) (view : W → V) (w : W) : Prop :=
  ∀ z, view z = view w → date z = date w

theorem report_cannot_improve (date : W → D) (view : W → V) (announce : V → O)
    (w : W) (h : Identifies date (announce ∘ view) w) : Identifies date view w :=
  fun z same => h z (congrArg announce same)

/-- Each new circumstance is chosen from remembered experience. The act
itself can depend on the full world and the entire history. Newest first. -/
def history (choose : List (Q × O) → Q) (act : W → List (Q × O) → Q → R)
    (read : R → O) (w : W) : ℕ → List (Q × O)
  | 0 => []
  | n + 1 =>
    let h := history choose act read w n
    let q := choose h
    (q, read (act w h q)) :: h

/-- A local condition on what a single act makes perceptible suffices for
every finite feedback history. Raw acts need not coincide. The premise must
include timing, private reasons and indirect effects if those are accessible. -/
theorem feedback_bound (date : W → D) (coarse : W → V)
    (choose : List (Q × O) → Q) (act : W → List (Q × O) → Q → R)
    (read : R → O) (visible : V → List (Q × O) → Q → O)
    (law : ∀ w h q, read (act w h q) = visible (coarse w) h q) (w : W) (n : ℕ) :
    Identifies date (fun z => history choose act read z n) w → Identifies date coarse w := by
  intro infer z same
  apply infer z
  have agree (m : ℕ) : history choose act read z m = history choose act read w m := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [history, ih, law, same]
  exact agree n

/-- The observer may stop or choose the next context from all preceding
observations. The continuations encode memory. Each realized path is finite. -/
inductive Plan (Q O : Type*) where
  | stop
  | ask (q : Q) (next : O → Plan Q O)

def run (see : W → Q → O) (w : W) : Plan Q O → List (Q × O)
  | .stop => []
  | .ask q next => (q, see w q) :: run see w (next (see w q))

def path (see : W → Q → O) (w : W) (p : Plan Q O) : List Q :=
  (run see w p).map Prod.fst

def fixed : List Q → Plan Q O
  | [] => .stop
  | q :: qs => .ask q fun _ => fixed qs

theorem fixed_path (see : W → Q → O) (w : W) (qs : List Q) :
    path see w (fixed qs) = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact congrArg (q :: ·) ih

/-- Even a different branch choice or stopping time first requires a different
observation along the actual path. Replay never inspects unrealized branches. -/
theorem replay_iff (see : W → Q → O) (w z : W) (p : Plan Q O) :
    run see z p = run see w p ↔ ∀ q ∈ path see w p, see z q = see w q := by
  induction p with
  | stop => simp [run, path]
  | ask q next ih =>
    by_cases h : see z q = see w q
    · simp [run, path, h, ih]
    · simp [run, path, h]

def trace (see : W → Q → O) (p : Plan Q O) (w : W) := run see w p

theorem identifies_iff_separates (date : W → D) (see : W → Q → O) (w : W) (p : Plan Q O) :
    Identifies date (trace see p) w ↔
      ∀ z, date z ≠ date w → ∃ q ∈ path see w p, see z q ≠ see w q := by
  constructor
  · intro h z diff
    by_contra! same
    exact diff (h z ((replay_iff see w z p).mpr same))
  · intro covers z eq
    by_contra diff
    obtain ⟨q, mem, changed⟩ := covers z diff
    exact changed ((replay_iff see w z p).mp eq q mem)

/-- At one actual world the shortest successful adaptive path costs exactly
as many observations as the smallest list separating all rival dates there.
The list can depend on the world. This gives no uniform advance strategy. -/
theorem adaptive_budget_iff (date : W → D) (see : W → Q → O) (w : W) (k : ℕ) :
    (∃ p : Plan Q O, (path see w p).length ≤ k ∧ Identifies date (trace see p) w) ↔
      ∃ qs : List Q, qs.length ≤ k ∧
        ∀ z, date z ≠ date w → ∃ q ∈ qs, see z q ≠ see w q := by
  constructor
  · rintro ⟨p, bound, h⟩
    exact ⟨_, bound, (identifies_iff_separates date see w p).mp h⟩
  · rintro ⟨qs, bound, h⟩
    refine ⟨fixed qs, ?_, (identifies_iff_separates date see w _).mpr ?_⟩
    · rw [fixed_path]
      exact bound
    · rw [fixed_path]
      exact h

theorem twin_blocks_all (date : W → D) (see : W → Q → O) {w z : W}
    (diff : date z ≠ date w) (same : ∀ q, see z q = see w q) :
    ∀ p, ¬ Identifies date (trace see p) w :=
  fun p h => diff (h z ((replay_iff see w z p).mpr fun q _ => same q))

/-- With finitely many rival worlds one rival must survive *all* contexts
if every finite experiment fails. Finiteness of the set of dates is weaker. -/
theorem finite_worlds_iff [Finite W] (date : W → D) (see : W → Q → O) (w : W) :
    (∀ p, ¬ Identifies date (trace see p) w) ↔
      ∃ z, date z ≠ date w ∧ ∀ q, see z q = see w q := by
  classical
  constructor
  · intro fails
    by_contra noTwin
    let Rivals := {z : W // date z ≠ date w}
    have sep : ∀ z : Rivals, ∃ q, see z.val q ≠ see w q := by
      intro z
      by_contra! same
      exact noTwin ⟨z.val, z.property, same⟩
    choose pick changed using sep
    let _ := Fintype.ofFinite Rivals
    let qs := (Finset.univ.toList : List Rivals).map pick
    apply fails (fixed qs)
    rw [identifies_iff_separates, fixed_path]
    intro z diff
    let x : Rivals := ⟨z, diff⟩
    exact ⟨pick x, List.mem_map.mpr ⟨x, by simp, rfl⟩, changed x⟩
  · rintro ⟨_, diff, same⟩
    exact twin_blocks_all date see diff same

/-- Zero means no signal. In every alternative the same other date applies,
but a signal arrives after an arbitrary positive delay. -/
def whichDate (delay : ℕ) : Bool := decide (0 < delay)

def arrived (delay t : ℕ) : Bool := decide (0 < delay ∧ delay ≤ t)

theorem two_dates_do_not_suffice :
    (∀ p, ¬ Identifies whichDate (trace arrived p) 0) ∧
    ¬ ∃ z, whichDate z ≠ whichDate 0 ∧ ∀ q, arrived z q = arrived 0 q := by
  constructor
  · intro p h
    let qs := (path arrived 0 p).toFinset
    let last := qs.sup id
    have same : run arrived (last + 1) p = run arrived 0 p := by
      apply (replay_iff ..).mpr
      intro q hq
      have le : q ≤ last := Finset.le_sup (f := id) (show q ∈ qs from List.mem_toFinset.mpr hq)
      simp [arrived, show ¬ last + 1 ≤ q by omega]
    have contra := h (last + 1) same
    simp [whichDate] at contra
  · rintro ⟨z, diff, same⟩
    cases z with
    | zero => exact diff rfl
    | succ n => simpa [arrived] using same (n + 1)

/-! ## A sharp local test for interval observations -/

/-- Each individual value is consistent with an interval of dates, possibly
unbounded. This holds for threshold actions and rounded countdowns. -/
def IntervalFibers (see : ℤ → Q → O) : Prop :=
  ∀ q a b c, a ≤ b → b ≤ c → see a q = see c q → see b q = see c q

/-- On the integer time line, ruling out the two neighbors rules out all
other instants for interval observations. The two exclusions may come from
different actions, even when every action by itself leaves many candidates. -/
theorem adjacent_iff (see : ℤ → Q → O) (intervals : IntervalFibers see)
    (d : ℤ) (p : Plan Q O) :
    Identifies id (trace see p) d ↔
      (∃ q ∈ path see d p, see (d - 1) q ≠ see d q) ∧
      (∃ q ∈ path see d p, see (d + 1) q ≠ see d q) := by
  rw [identifies_iff_separates]
  simp only [id_eq]
  constructor
  · intro h
    exact ⟨h (d - 1) (by omega), h (d + 1) (by omega)⟩
  · rintro ⟨⟨q, hq, left⟩, ⟨r, hr, right⟩⟩ z diff
    rcases lt_or_gt_of_ne diff with before | after
    · exact ⟨q, hq, fun eq => left (intervals q z (d - 1) d (by omega) (by omega) eq)⟩
    · refine ⟨r, hr, fun eq => right ?_⟩
      exact (intervals r d (d + 1) z (by omega) (by omega) eq.symm).trans eq

/-! ## The same raw timing data with two different rules for action -/

/-- d is an hour on a common integer clock. The underlying record holds
the present time and remaining duration. No access to the pair is assumed. -/
def timing (d t : ℤ) : ℤ × ℤ := (t, d - t)

/-- The visible action depends on how many calendar weeks apart the dates
are. Think of a preparation stage indexed by a whole number of weeks. -/
def calendar : Channel ℤ ℤ (ℤ × ℤ) ℤ where
  record := timing
  access x := (x.1 + x.2) / 168 - x.1 / 168

/-- The stage instead depends on how many whole weeks remain as of now. -/
def rolling : Channel ℤ ℤ (ℤ × ℤ) ℤ where
  record := timing
  access x := x.2 / 168

def day (d : ℤ) := d / 24
def week (d : ℤ) := d / 168

/-- Pick another hour one day away in the same seven-day interval. -/
private theorem other_day (d offset : ℤ) :
    ∃ z, day z ≠ day d ∧ (z - offset) / 168 = (d - offset) / 168 := by
  unfold day
  by_cases early : (d - offset) % 168 < 144
  · exact ⟨d + 24, by omega, by omega⟩
  · exact ⟨d - 24, by omega, by omega⟩

theorem calendar_reveals_week_hides_day (d : ℤ) :
    (∀ t, Identifies week (fun z => calendar.seen z t) d) ∧
    (∀ p, ¬ Identifies day (trace calendar.seen p) d) := by
  constructor
  · intro t z same
    simp only [Channel.seen, calendar, timing] at same
    unfold week
    omega
  · obtain ⟨z, diff, equal⟩ := other_day d 0
    apply twin_blocks_all day calendar.seen diff
    intro t
    simp only [Channel.seen, calendar, timing]
    omega

/-- The observer can influence the next situation and the act can respond to
previous acts. Here the accessible effects can vary with the preparation
stage, context and full human history. -/
theorem calendar_feedback_hides_day (choose : List (ℤ × O) → ℤ)
    (act : ℤ → List (ℤ × O) → ℤ → R) (read : R → O)
    (respond : ℤ → List (ℤ × O) → ℤ → O)
    (law : ∀ d h t, read (act d h t) = respond (calendar.seen d t) h t)
    (d : ℤ) (n : ℕ) :
    ¬ Identifies day (fun z => history choose act read z n) d := by
  have factor (z : ℤ) (h : List (ℤ × O)) (t : ℤ) :
      read (act z h t) = respond (week z - t / 168) h t := by
    rw [law]
    have eq : calendar.seen z t = week z - t / 168 := by
      simp only [Channel.seen, calendar, timing, week]
      omega
    rw [eq]
  intro knows
  have inferred := feedback_bound day week choose act read
    (fun v h t => respond (v - t / 168) h t) factor d n knows
  obtain ⟨z, diff, same⟩ := other_day d 0
  exact diff (inferred z (by simpa [week] using same))

theorem rolling_once_hides_day (d t : ℤ) :
    ¬ Identifies day (fun z => rolling.seen z t) d := by
  obtain ⟨z, diff, equal⟩ := other_day d t
  exact fun h => diff (h z equal)

/-- A shift of just one hour in the reference time can reveal all 168
possibilities down to one. This formula needs neither a message naming the
hour nor an intentional search for it. -/
theorem rolling_change_decodes_hour (d t : ℤ)
    (change : rolling.seen d t ≠ rolling.seen d (t + 1)) :
    d = t + 168 * rolling.seen d t := by
  simp only [Channel.seen, rolling, timing] at *
  omega

theorem rolling_interval : IntervalFibers rolling.seen := by
  intro q a b c ab bc eq
  simp only [Channel.seen, rolling, timing] at *
  omega

/-- Exact criterion for an arbitrary realized path, including histories with
gaps. Both sides of a weekly boundary must be sampled modulo the week. -/
theorem rolling_exact_iff (d : ℤ) (p : Plan ℤ ℤ) :
    Identifies id (trace rolling.seen p) d ↔
      (∃ t ∈ path rolling.seen d p, (d - t) % 168 = 0) ∧
      (∃ t ∈ path rolling.seen d p, (d - t) % 168 = 167) := by
  have lower (t : ℤ) :
      rolling.seen (d - 1) t ≠ rolling.seen d t ↔ (d - t) % 168 = 0 := by
    simp only [Channel.seen, rolling, timing]
    omega
  have upper (t : ℤ) :
      rolling.seen (d + 1) t ≠ rolling.seen d t ↔ (d - t) % 168 = 167 := by
    simp only [Channel.seen, rolling, timing]
    omega
  rw [adjacent_iff _ rolling_interval]
  simp_rw [lower, upper]

/-- A schedule fixed in advance works at every possible date precisely
when it samples every hourly phase of a week. -/
theorem fixed_schedule_iff (times : List ℤ) :
    (∀ d, Identifies id (trace rolling.seen (fixed times)) d) ↔
    ∀ r : ℤ, 0 ≤ r → r < 168 → ∃ t ∈ times, t % 168 = r := by
  simp_rw [rolling_exact_iff, fixed_path]
  constructor
  · intro h r lo hi
    obtain ⟨t, mem, eq⟩ := (h r).1
    exact ⟨t, mem, by omega⟩
  · intro h d
    obtain ⟨t, ht, et⟩ := h (d % 168) (by omega) (by omega)
    obtain ⟨u, hu, eu⟩ := h ((d + 1) % 168) (by omega) (by omega)
    exact ⟨⟨t, ht, by omega⟩, ⟨u, hu, by omega⟩⟩

theorem one_week_suffices (start d : ℤ) :
    Identifies id (trace rolling.seen
      (fixed ((List.range 168).map fun i : ℕ => start + (i : ℤ)))) d := by
  apply (fixed_schedule_iff _).mpr _ d
  intro r lo hi
  let i := ((r - start) % 168).toNat
  refine ⟨start + (i : ℤ), List.mem_map.mpr ⟨i, List.mem_range.mpr ?_, rfl⟩, ?_⟩ <;>
    unfold i <;> omega

/-! ## Applying the DDF countdown theorem with a derived witness -/

open DDF.UnifiedReality.MetaphysicsAndTheology.RelativityEternityIncarnationAndRivals

def datedHistory (p : Plan ℤ ℤ) (d t : ℤ) := (t, trace calendar.seen p d)

/-- The blinded pair required by DDF now follows from the calendar rule, even
with the entire adaptive record and exact current time available together. -/
theorem calendar_countdown_requires_both (p : Plan ℤ ℤ) :
    (¬ ∃ f : ℤ → ℤ, ∀ d t, f d = d - t) ∧
    (¬ ∃ g : ℤ × List (ℤ × ℤ) → ℤ, ∀ d t, g (datedHistory p d t) = d - t) ∧
    ∃ k : ℤ × (ℤ × List (ℤ × ℤ)) → ℤ, ∀ d t, k (d, datedHistory p d t) = d - t := by
  have fails := (calendar_reveals_week_hides_day 0).2 p
  unfold Identifies at fails
  push Not at fails
  obtain ⟨z, same, diff⟩ := fails
  have blind : datedHistory p z 0 = datedHistory p 0 0 := congrArg (Prod.mk (0 : ℤ)) same
  exact countdown_needs_both_respects (fun w _ => w) (datedHistory p) id
    (fun _ _ _ => rfl) ⟨id, fun _ _ => rfl⟩ ⟨Prod.fst, fun _ _ => rfl⟩
    blind (fun eq => diff (congrArg day eq))

/-! ## A stronger failure of checking one observation at a time -/

/-- No possible date has been ruled out. This says nothing about changes in
relative probabilities. No probability law on the worlds has been specified. -/
def RetainsEveryDate (date : W → D) (view : W → V) (w : W) : Prop :=
  ∀ x, ∃ z, date z = date x ∧ view z = view w

/-- Two readings of a clock with a common unknown additive offset. The first
coordinate is the target time relative to the reference event, the second the
offset. The two visible readings belong to the same world. -/
def offsetClock (w : ℤ × ℤ) (later : Bool) : ℤ :=
  if later then w.2 + w.1 else w.2

theorem separately_uninformative_jointly_exact (w : ℤ × ℤ) :
    (∀ q, RetainsEveryDate Prod.fst (fun z => offsetClock z q) w) ∧
    Identifies Prod.fst (trace offsetClock (fixed [false, true])) w := by
  constructor
  · intro q x
    cases q with
    | false => exact ⟨(x.1, w.2), rfl, rfl⟩
    | true => exact ⟨(x.1, w.2 + w.1 - x.1), rfl, by simp [offsetClock]⟩
  · intro z same
    have agree := (replay_iff ..).mp same
    rw [fixed_path] at agree
    have a := agree false (by simp)
    have b := agree true (by simp)
    simp only [offsetClock, Bool.false_eq_true, ↓reduceIte] at a b
    omega

#print axioms raw_state_decodes_every_date
#print axioms report_cannot_improve
#print axioms feedback_bound
#print axioms adaptive_budget_iff
#print axioms finite_worlds_iff
#print axioms two_dates_do_not_suffice
#print axioms adjacent_iff
#print axioms calendar_reveals_week_hides_day
#print axioms calendar_feedback_hides_day
#print axioms rolling_once_hides_day
#print axioms rolling_change_decodes_hour
#print axioms rolling_exact_iff
#print axioms fixed_schedule_iff
#print axioms one_week_suffices
#print axioms calendar_countdown_requires_both
#print axioms separately_uninformative_jointly_exact

end DDF.Explorations.Q16
