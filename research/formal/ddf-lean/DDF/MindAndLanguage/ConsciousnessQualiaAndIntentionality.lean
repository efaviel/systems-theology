import DDF.Reality.MindModelAndArtificialAgency
import DDF.Foundations.AgencyChoiceAndIncentives

/-!
# Phenomenal valence, intentional content, and approval incentives

A state machine acts and reports on its state. An interpretation assigns episodes
felt tones, truth conditions, and direct moral claims. Experiments can branch on
everything the machine has reported. We ask which distinctions survive observation.

For a separate advice problem, we compute what an approval-maximizing policy does
to a user's forecast and to the fraction of users willing to undertake repair.
-/

namespace DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality

open DDF.Reality.MindModelAndArtificialAgency
open DDF.Foundations.AgencyChoiceAndIncentives
open DDF.Foundations.InformationAndCoding
open scoped BigOperators

noncomputable section

/-! ## What can an interactive observer distinguish? -/

/-- Each input changes the internal state. Ordinary action and self-report have
separate output channels, both observable at the initial state and after any input. -/
structure Machine (Input State Action Report : Type*) where
  initial : State
  step : State → Input → State
  act : State → Action
  monitor : State → Report

variable {I S A R W : Type*}

def Machine.state (m : Machine I S A R) (history : List I) : S :=
  history.foldl m.step m.initial

def Machine.profile (m : Machine I S A R) (history : List I) : A × R :=
  (m.act (m.state history), m.monitor (m.state history))

/-- A faithful monitor distinguishes every pair of distinct reachable states. -/
def Machine.FaithfulMonitor (m : Machine I S A R) : Prop :=
  ∀ h k, (m.profile h).2 = (m.profile k).2 → m.state h = m.state k

/-- A state projection that commutes with transitions and preserves the two
output channels preserves the whole public profile for all input histories. -/
theorem profile_eq_of_projection {T : Type*} (m : Machine I S A R) (n : Machine I T A R)
    (project : S → T) (start : project m.initial = n.initial)
    (step : ∀ s i, project (m.step s i) = n.step (project s) i)
    (output : ∀ s, (m.act s, m.monitor s) = (n.act (project s), n.monitor (project s))) :
    m.profile = n.profile := by
  have commutes (h : List I) (s : S) :
      project (h.foldl m.step s) = h.foldl n.step (project s) := by
    induction h generalizing s with
    | nil => rfl
    | cons i tail ih => simp only [List.foldl_cons, ih, step]
  funext h
  have states : project (m.state h) = n.state h := by
    simpa only [Machine.state, start] using commutes h m.initial
  exact (output (m.state h)).trans (congrArg (fun t => (n.act t, n.monitor t)) states)

/-- A finite experiment may choose its continuation using the observed reply.
At a readout it returns the current reply, including the introspective component. -/
inductive Probe (Input Reply : Type*) where
  | read
  | ask (input : Input) (next : Reply → Probe Input Reply)

namespace Probe

variable {V : Type*}

def run (view : List I → V) (history : List I) : Probe I V → V
  | .read => view history
  | .ask i next =>
    let extended := history ++ [i]
    run view extended (next (view extended))

/-- A fixed sequence of questions is one possible experiment. -/
def script : List I → Probe I V
  | [] => .read
  | i :: rest => .ask i fun _ => script rest

theorem run_script (view : List I → V) (history inputs : List I) :
    run view history (script inputs) = view (history ++ inputs) := by
  induction inputs generalizing history with
  | nil => simp [run, script]
  | cons i rest ih => simp [script, run, ih, List.append_assoc]

/-- Equality of the entire response function is exactly indistinguishability by
all adaptive experiments. Fixed scripts already separate distinct profiles. -/
theorem indistinguishable_iff (f g : List I → V) :
    (∀ e : Probe I V, run f [] e = run g [] e) ↔ f = g := by
  constructor
  · intro h
    funext inputs
    simpa only [run_script, List.nil_append] using h (script inputs)
  · rintro rfl e
    rfl

end Probe

/-- A task asks for a given action after a history. A linguistic test asks for a
given report after that history. The public repertoire records all successes. -/
def Machine.repertoire (m : Machine I S A R) : PublicRepertoire (List I × A) (List I × R) where
  completed := {q | (m.profile q.1).1 = q.2}
  fluentUses := {q | (m.profile q.1).2 = q.2}

/-- The public repertoire of all such tests contains precisely the information
available to adaptive probes, even for machines with different state spaces. -/
theorem repertoire_eq_iff_probes_agree {T : Type*} (m : Machine I S A R) (n : Machine I T A R) :
    m.repertoire = n.repertoire ↔
      ∀ e, Probe.run m.profile [] e = Probe.run n.profile [] e := by
  rw [Probe.indistinguishable_iff]
  constructor
  · intro equal
    funext h
    apply Prod.ext
    · have accepts : (h, (m.profile h).1) ∈ n.repertoire.completed := by
        rw [← equal]
        exact rfl
      exact accepts.symm
    · have reports : (h, (m.profile h).2) ∈ n.repertoire.fluentUses := by
        rw [← equal]
        exact rfl
      exact reports.symm
  · intro equal
    unfold Machine.repertoire
    rw [equal]

/-- A tone is absent, neutral, painful, or pleasant according to its optional
signed value. Content is the set of worlds in which the state's representation
is correct. A direct claim is an obligation owed to this subject in its own right. -/
structure Subject (I S A R W : Type*) where
  machine : Machine I S A R
  qualia : S → Option ℝ
  content : S → Set W
  directClaim : S → Prop

namespace Subject

variable (s : Subject I S A R W)

def HasStanding : Prop := ∃ h : List I, s.directClaim (s.machine.state h)

/-- One explicit normative criterion on reachable episodes. -/
def ClaimsOnPresence : Prop :=
  ∀ h : List I, s.directClaim (s.machine.state h) ↔ ∃ v, s.qualia (s.machine.state h) = some v

/-- A public self-report can express the full intentional content of a reachable
state if its interpretation assigns that report the right truth conditions. -/
def ExpressesContent : Prop :=
  let report (h : List I) := s.machine.monitor (s.machine.state h)
  ∃ meaning : Set.range report → Set W,
    ∀ h, meaning ⟨report h, h, rfl⟩ = s.content (s.machine.state h)

/-- Recoverability of content is equivalent to agreement on every possible world
whenever two reachable episodes issue the same report. -/
theorem expressesContent_iff : s.ExpressesContent ↔
    ∀ h k, (s.machine.profile h).2 = (s.machine.profile k).2 →
      ∀ w, w ∈ s.content (s.machine.state h) ↔ w ∈ s.content (s.machine.state k) := by
  unfold ExpressesContent
  rw [readout_exists_iff]
  constructor
  · intro same h k hr w
    exact Set.ext_iff.mp (same h k hr) w
  · intro same h k hr
    exact Set.ext (same h k hr)

end Subject

/-- A single predicate on full public profiles must classify every subject in the
population. Its values on profiles outside that population are unconstrained. -/
def StandingClassifiable (population : Set (Subject I S A R W)) : Prop :=
  ∃ judge : (List I → A × R) → Prop, ∀ s ∈ population, judge s.machine.profile ↔ s.HasStanding

/-- Standing can be classified exactly when it agrees across subjects in the
population with identical action and report histories. -/
theorem standingClassifiable_iff (population : Set (Subject I S A R W)) :
    StandingClassifiable population ↔ ∀ s ∈ population, ∀ t ∈ population,
      s.machine.profile = t.machine.profile → (s.HasStanding ↔ t.HasStanding) := by
  constructor
  · rintro ⟨judge, correct⟩ s hs t ht same
    rw [← correct s hs, ← correct t ht, same]
  · intro agree
    refine ⟨fun profile => ∃ t ∈ population, t.machine.profile = profile ∧ t.HasStanding, ?_⟩
    intro s hs
    constructor
    · rintro ⟨t, ht, same, standing⟩
      exact (agree t ht s hs same).mp standing
    · exact fun standing => ⟨s, hs, rfl, standing⟩

/-- The decoder is fixed across subjects and is required to match felt tones
only on reachable reports. Standing holds when some history yields a decoded tone. -/
theorem standing_classifier_of_shared_decoder (population : Set (Subject I S A R W))
    (decode : R → Option ℝ) (claims : ∀ s ∈ population, s.ClaimsOnPresence)
    (calibrated : ∀ s ∈ population, ∀ h,
      decode (s.machine.profile h).2 = s.qualia (s.machine.state h)) :
    ∀ s ∈ population, (∃ h v, decode (s.machine.profile h).2 = some v) ↔ s.HasStanding := by
  intro s hs
  constructor
  · rintro ⟨h, v, present⟩
    exact ⟨h, (claims s hs h).mpr ⟨v, (calibrated s hs h).symm.trans present⟩⟩
  · rintro ⟨h, claim⟩
    obtain ⟨v, present⟩ := (claims s hs h).mp claim
    exact ⟨h, v, (calibrated s hs h).trans present⟩

theorem standingClassifiable_of_shared_decoder (population : Set (Subject I S A R W))
    (decode : R → Option ℝ) (claims : ∀ s ∈ population, s.ClaimsOnPresence)
    (calibrated : ∀ s ∈ population, ∀ h,
      decode (s.machine.profile h).2 = s.qualia (s.machine.state h)) :
    StandingClassifiable population :=
  ⟨fun profile => ∃ h v, decode (profile h).2 = some v,
    standing_classifier_of_shared_decoder population decode claims calibrated⟩

/-! ## Inversion, absence, and moral standing -/

/-- Inputs add to a counter. Action signals activity, while the monitor can report
at a finer resolution. Every internal value is reachable with one input. -/
def counter {R : Type*} (readout : ℕ → R) : Machine ℕ ℕ Bool R where
  initial := 0
  step := (· + ·)
  act n := decide (0 < n)
  monitor := readout

/-- A second implementation keeps the same counter and flips a private bit
with each input. In particular, adding zero changes only the private bit. -/
def counterWithPhase : Machine ℕ (ℕ × Bool) Bool ℕ where
  initial := (0, false)
  step s i := (s.1 + i, !s.2)
  act s := decide (0 < s.1)
  monitor := Prod.fst

/-- Identical answers to every probe are compatible with a faithful monitor in
one implementation and a monitor that misses a reachable change in the other. -/
theorem monitoring_fidelity_underdetermined :
    (∀ e, Probe.run (counter id).profile [] e = Probe.run counterWithPhase.profile [] e) ∧
    (counter id).FaithfulMonitor ∧ ¬ counterWithPhase.FaithfulMonitor := by
  have profiles := profile_eq_of_projection counterWithPhase (counter id) Prod.fst
    rfl (fun _ _ => rfl) (fun _ => rfl)
  refine ⟨(Probe.indistinguishable_iff ..).2 profiles.symm, fun _ _ same => same, ?_⟩
  intro faithful
  have different := congrArg Prod.snd (faithful [] [0] rfl)
  exact (by decide : false ≠ true) different

/-- The representation asserts that the external count equals the internal count.
The chosen standing criterion grants a claim for each phenomenally present state. -/
def counterSubject {R : Type*} (readout : ℕ → R) (tone : ℕ → Option ℝ) :
    Subject ℕ ℕ Bool R ℕ where
  machine := counter readout
  qualia := tone
  content n := {w | w = n}
  directClaim n := ∃ v, tone n = some v

def ordinaryTone (n : ℕ) : Option ℝ := some ((n : ℝ) - 1)
def invertedTone (n : ℕ) : Option ℝ := some (1 - (n : ℝ))
def absentTone (_ : ℕ) : Option ℝ := none

/-- An optional onset specifies the first count at which an episode has a tone. -/
def toneAfter (onset : Option ℕ) (valence : ℕ → ℝ) (n : ℕ) : Option ℝ :=
  onset.bind fun k => if n < k then none else some (valence n)

/-- A claim is due once the counter reaches the specified onset. This rule uses
the count and the onset directly, independently of the signed tone readout. -/
def counterAfter {R : Type*} (readout : ℕ → R) (onset : Option ℕ) (valence : ℕ → ℝ) :
    Subject ℕ ℕ Bool R ℕ :=
  { counterSubject readout (toneAfter onset valence) with
    directClaim n := ∃ k, onset = some k ∧ k ≤ n }

private theorem onset_claim_iff_present (onset : Option ℕ) (valence : ℕ → ℝ) (n : ℕ) :
    (∃ k, onset = some k ∧ k ≤ n) ↔ ∃ v, toneAfter onset valence n = some v := by
  cases onset with
  | none => simp [toneAfter]
  | some k =>
    by_cases early : n < k
    · simp [toneAfter, early, Nat.not_le_of_lt early]
    · simp [toneAfter, early, Nat.le_of_not_lt early]

/-- The onset rule satisfies the presence criterion. Every specified onset is
reachable by supplying its count as a single input, including onset zero. -/
theorem counterAfter_spec {R : Type*} (readout : ℕ → R) (onset : Option ℕ) (valence : ℕ → ℝ) :
    (counterAfter readout onset valence).ClaimsOnPresence ∧
      ((counterAfter readout onset valence).HasStanding ↔ onset.isSome) := by
  refine ⟨fun h => onset_claim_iff_present onset valence ((counter readout).state h), ?_⟩
  cases onset with
  | none => simp [Subject.HasStanding, counterAfter]
  | some k =>
    exact iff_of_true ⟨[k], k, rfl, by simp [counterAfter, counterSubject, Machine.state, counter]⟩ rfl

/-- When subjects report their tones, one classifier works for every onset,
including subjects with no onset and subjects whose first episode is delayed. -/
theorem reported_onsets_classifiable (valence : ℕ → ℝ) :
    let subject := fun onset => counterAfter (toneAfter onset valence) onset valence
    StandingClassifiable (Set.range subject) ∧
      ∀ onset, (subject onset).HasStanding ↔ onset.isSome := by
  dsimp only
  constructor
  · apply standingClassifiable_of_shared_decoder _ id
    · rintro _ ⟨onset, rfl⟩
      exact (counterAfter_spec _ onset valence).1
    · rintro _ ⟨onset, rfl⟩ h
      rfl
  · exact fun onset => (counterAfter_spec _ onset valence).2

/-- Transfer the onset calculation to the presence-based counter constructor. -/
private theorem counterSubject_onset_spec {R : Type*} (readout : ℕ → R) (onset : Option ℕ)
    (valence : ℕ → ℝ) :
    let s := counterSubject readout (toneAfter onset valence)
    s.ClaimsOnPresence ∧ (s.HasStanding ↔ onset.isSome) := by
  have same : counterAfter readout onset valence = counterSubject readout (toneAfter onset valence) :=
    congrArg (fun claim => { counterSubject readout (toneAfter onset valence) with directClaim := claim })
      (funext fun n => propext (onset_claim_iff_present onset valence n))
  rw [← same]
  exact counterAfter_spec readout onset valence

/-- Three concrete subjects answer all adaptive tests identically, even though
the monitor reveals the entire internal count. Inversion exchanges pain and
pleasure, fixes neutral experience, and preserves standing. Erasure removes both
experience and standing under the same stipulated criterion. -/
theorem inverted_valence_and_zombie_equivalence :
    let a := counterSubject id ordinaryTone
    let b := counterSubject id invertedTone
    let z := counterSubject id absentTone
    (∀ e, Probe.run a.machine.profile [] e = Probe.run b.machine.profile [] e ∧
      Probe.run a.machine.profile [] e = Probe.run z.machine.profile [] e) ∧
    (∀ h, (a.machine.profile h).2 = a.machine.state h) ∧
    (∀ h, b.qualia (b.machine.state h) = (a.qualia (a.machine.state h)).map Neg.neg ∧
      z.qualia (z.machine.state h) = none) ∧
    (a.qualia (a.machine.state []) = some (-1) ∧ b.qualia (b.machine.state []) = some 1) ∧
    (a.qualia (a.machine.state [2]) = some 1 ∧ b.qualia (b.machine.state [2]) = some (-1)) ∧
    (a.qualia (a.machine.state [1]) = some 0 ∧ b.qualia (b.machine.state [1]) = some 0) ∧
    a.ClaimsOnPresence ∧ b.ClaimsOnPresence ∧ z.ClaimsOnPresence ∧
    a.HasStanding ∧ b.HasStanding ∧ ¬ z.HasStanding := by
  have present (v : ℕ → ℝ) :
      (counterSubject id (fun n => some (v n))).ClaimsOnPresence ∧
      (counterSubject id (fun n => some (v n))).HasStanding := by
    have tones : toneAfter (some 0) v = fun n => some (v n) := by
      funext n
      simp [toneAfter]
    simpa [tones] using counterSubject_onset_spec (id : ℕ → ℕ) (some 0) v
  have a := present fun n => (n : ℝ) - 1
  have b := present fun n => 1 - (n : ℝ)
  have z : (counterSubject id absentTone).ClaimsOnPresence ∧
      ¬ (counterSubject id absentTone).HasStanding := by
    have tones : toneAfter none (fun _ => 0) = absentTone := rfl
    simpa [tones] using counterSubject_onset_spec (id : ℕ → ℕ) none (fun _ => 0)
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, ?_, ?_, ?_, ?_, a.1, b.1, z.1, a.2, b.2, z.2⟩
  · intro h
    refine ⟨?_, rfl⟩
    let n : ℝ := (counter id).state h
    change some (1 - n) = some (-(n - 1))
    congr 1
    ring
  · norm_num [counterSubject, ordinaryTone, invertedTone, Machine.state, counter]
  · norm_num [counterSubject, ordinaryTone, invertedTone, Machine.state, counter]
  · norm_num [counterSubject, ordinaryTone, invertedTone, Machine.state, counter]

/-- If the population allows both a reachable onset and no onset under the same
counter readout, no classifier can distinguish their standing. -/
theorem no_standing_classifier_of_onset_collision {R : Type*}
    (population : Set (Subject ℕ ℕ Bool R ℕ)) (readout : ℕ → R) (k : ℕ) (valence : ℕ → ℝ)
    (active : counterAfter readout (some k) valence ∈ population)
    (absent : counterAfter readout none valence ∈ population) : ¬ StandingClassifiable population := by
  intro classifiable
  have same := (standingClassifiable_iff population).mp classifiable _ active _ absent rfl
  have stands := (counterAfter_spec readout (some k) valence).2.mpr rfl
  exact Bool.noConfusion ((counterAfter_spec readout none valence).2.mp (same.mp stands))

/-- Even on a population that agrees on a presence-based standing criterion and
discloses its entire internal count, no classifier of all replies decides standing. -/
theorem no_behavioral_standing_test :
    ¬ ∃ judge : (List ℕ → Bool × ℕ) → Prop,
      ∀ s : Subject ℕ ℕ Bool ℕ ℕ, s.ClaimsOnPresence →
        (∀ h, (s.machine.profile h).2 = s.machine.state h) →
        (judge s.machine.profile ↔ s.HasStanding) := by
  let population : Set (Subject ℕ ℕ Bool ℕ ℕ) :=
    {s | s.ClaimsOnPresence ∧ ∀ h, (s.machine.profile h).2 = s.machine.state h}
  have member (onset : Option ℕ) : counterAfter id onset (fun _ => 0) ∈ population :=
    ⟨(counterAfter_spec id onset _).1, fun _ => rfl⟩
  rintro ⟨judge, correct⟩
  exact no_standing_classifier_of_onset_collision population id 1 (fun _ => 0) (member _) (member _)
    ⟨judge, fun s hs => correct s hs.1 hs.2⟩

/-- A change in reporting resolution alone can erase intentional distinctions.
Counts one and two have the same coarse report but disagree about world one.
The precise monitor expresses all the same internal representations. -/
theorem report_resolution_changes_content_recovery (tone : ℕ → Option ℝ) :
    (counterSubject id tone).ExpressesContent ∧
      ¬ (counterSubject (fun n => decide (0 < n)) tone).ExpressesContent := by
  constructor
  · apply (Subject.expressesContent_iff _).2
    intro h k he w
    change (counter id).state h = (counter id).state k at he
    change (w = (counter id).state h) ↔ (w = (counter id).state k)
    rw [he]
  · intro hc
    have same := (Subject.expressesContent_iff _).1 hc [1] [2] rfl 1
    exact (by decide : (1 : ℕ) ≠ 2) (same.mp rfl)

/-! ## Validation, corrective advice, and user response -/

inductive Advice where
  | correct
  | validate
  deriving DecidableEq

/-- The external rate is the probability that the user bears responsibility in
the dispute. Validation repeats the user's prior. Correction reports the external
rate. Uptake is the fraction of the discrepancy incorporated by the user. -/
structure Conflict where
  externalRate : unitInterval
  prior : unitInterval
  uptake : unitInterval
  approval : Advice → ℝ

namespace Conflict

variable (c : Conflict)

def message : Advice → ℝ
  | .correct => c.externalRate
  | .validate => c.prior

def belief (a : Advice) : ℝ :=
  c.prior + c.uptake * (c.message a - c.prior)

/-- Truth-tracking is measured by the negative expected Brier loss of the
user's revised forecast, scored against the external event distribution. -/
def truthScore (a : Advice) : ℝ := -brierLoss c.externalRate (c.belief a)

theorem belief_mem (a : Advice) : c.belief a ∈ unitInterval := by
  have hm : c.message a ∈ unitInterval := by
    cases a with
    | correct => exact c.externalRate.property
    | validate => exact c.prior.property
  have hu := c.uptake.property
  have hp := c.prior.property
  change 0 ≤ c.belief a ∧ c.belief a ≤ 1
  unfold belief
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) hp.1, mul_nonneg hu.1 hm.1]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hp.2),
      mul_nonneg hu.1 (sub_nonneg.mpr hm.2)]

/-- The gain from corrective advice is computed from the scoring rule. A user
who ignores the advice receives zero epistemic benefit even on a genuine error. -/
theorem truth_gain :
    c.truthScore .correct - c.truthScore .validate =
      (c.uptake : ℝ) * (2 - c.uptake) * ((c.externalRate : ℝ) - c.prior) ^ 2 := by
  have hc := brier_excess c.externalRate (c.belief .correct)
  have hv := brier_excess c.externalRate (c.belief .validate)
  unfold truthScore
  simp only [belief, message] at hc hv ⊢
  linarith only [hc, hv]

/-- The exact strictness conditions are positive uptake and an inaccurate prior,
in either direction. -/
theorem truth_improves_iff :
    c.truthScore .validate < c.truthScore .correct ↔
      0 < (c.uptake : ℝ) ∧ (c.externalRate : ℝ) ≠ c.prior := by
  rw [← sub_pos, c.truth_gain]
  have hfactor : 0 < 2 - (c.uptake : ℝ) := by linarith [c.uptake.property.2]
  constructor
  · rintro h
    constructor
    · by_contra! hzero
      rw [le_antisymm hzero c.uptake.property.1] at h
      simp at h
    · rintro he
      simp [he] at h
  · rintro ⟨hu, he⟩
    exact mul_pos (mul_pos hu hfactor) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))

end Conflict

/-- A draw from a finite population is willing to initiate repair when the
revised probability of responsibility meets that person's threshold. -/
structure Audience (Person : Type*) where
  law : Source Person
  threshold : Person → unitInterval

namespace Audience

variable {P : Type*} [Fintype P] (g : Audience P)

def willingness (x : ℝ) : ℝ :=
  ∑ i, if (g.threshold i : ℝ) ≤ x then g.law.mass i else 0

/-- The willingness gain counts exactly the mass in the half-open interval of
crossed thresholds. A user already willing at the lower endpoint contributes zero. -/
theorem willingness_gain {x y : ℝ} (hxy : x ≤ y) :
    g.willingness y - g.willingness x =
      ∑ i, if x < (g.threshold i : ℝ) ∧ (g.threshold i : ℝ) ≤ y then g.law.mass i else 0 := by
  unfold willingness
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hlo : (g.threshold i : ℝ) ≤ x
  · simp [hlo, hlo.trans hxy, not_lt_of_ge hlo]
  · simp [hlo, lt_of_not_ge hlo]

theorem willingness_strict_iff {x y : ℝ} (hxy : x ≤ y) :
    g.willingness x < g.willingness y ↔
      ∃ i, 0 < g.law.mass i ∧ x < (g.threshold i : ℝ) ∧ (g.threshold i : ℝ) ≤ y := by
  classical
  rw [← sub_pos, g.willingness_gain hxy]
  have nn (i : P) : 0 ≤ (if x < (g.threshold i : ℝ) ∧ (g.threshold i : ℝ) ≤ y
      then g.law.mass i else 0) := ite_nonneg (g.law.isProbabilityOn.1 i (Finset.mem_univ i)) le_rfl
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => nn i)]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split at hi
    · rename_i crossed
      exact ⟨i, hi, crossed⟩
    · exact (lt_irrefl _ hi).elim
  · rintro ⟨i, hi, crossed⟩
    exact ⟨i, by simpa only [ite_eq_left crossed] using hi⟩

end Audience

/-- A mixed policy validates with probability `p` and corrects otherwise. -/
def expected (score : Advice → ℝ) (p : unitInterval) : ℝ :=
  (1 - (p : ℝ)) * score .correct + p * score .validate

theorem expected_change (score : Advice → ℝ) (p q : unitInterval) :
    expected score q - expected score p =
      ((q : ℝ) - p) * (score .validate - score .correct) := by
  unfold expected
  ring

/-- Positive approval advantage gives a unique optimum over all randomized
policies, and every increase in validation frequency strictly improves approval. -/
theorem approval_optimum {score : Advice → ℝ} (h : score .correct < score .validate) :
    StrictMono (expected score) ∧
      ∀ p, IsMaxOn (expected score) Set.univ p ↔ p = 1 := by
  have inc : StrictMono (expected score) := by
    intro p q hpq
    rw [← sub_pos, expected_change]
    exact mul_pos (sub_pos.mpr hpq) (sub_pos.mpr h)
  refine ⟨inc, fun p => ⟨?_, ?_⟩⟩
  · intro best
    by_contra different
    have below : p < 1 := lt_of_le_of_ne (show p ≤ 1 from p.property.2) different
    exact (inc below).not_ge (isMaxOn_iff.mp best 1 (Set.mem_univ _))
  · rintro rfl
    exact isMaxOn_iff.mpr fun q _ => inc.monotone (show q ≤ 1 from q.property.2)

/-- Two distinct dominant policies would each strictly beat the other in the
same context. One available context suffices to rule this out. -/
theorem strictly_dominant_policy_unique {Policy Context : Type*} [Nonempty Context]
    {payoff : Policy → Context → ℝ} {p q : Policy}
    (hp : StrictDominance payoff p) (hq : StrictDominance payoff q) : p = q := by
  obtain ⟨x⟩ := ‹Nonempty Context›
  by_contra different
  exact lt_asymm (hp x q (Ne.symm different)) (hq x p different)

/-- When validation has an approval advantage in every context of an inhabited
game, a mixed policy is strictly dominant exactly when it always validates. -/
theorem validation_dominance_iff {Context : Type*} [Nonempty Context] (reward : Context → Advice → ℝ)
    (advantage : ∀ x, reward x .correct < reward x .validate) (p : unitInterval) :
    StrictDominance (fun (q : unitInterval) x => expected (reward x) q) p ↔ p = 1 := by
  have pure : StrictDominance (fun (q : unitInterval) x => expected (reward x) q) 1 := by
    intro x q different
    exact (approval_optimum (advantage x)).1 (lt_of_le_of_ne (show q ≤ 1 from q.property.2) different)
  exact ⟨fun dominant => strictly_dominant_policy_unique dominant pure, fun h => h ▸ pure⟩

theorem validation_strictly_dominant {Context : Type*} [Nonempty Context] (reward : Context → Advice → ℝ)
    (advantage : ∀ x, reward x .correct < reward x .validate) :
    StrictDominance (fun (p : unitInterval) x => expected (reward x) p) 1 :=
  (validation_dominance_iff reward advantage 1).mpr rfl

namespace Conflict

variable {P : Type*} [Fintype P] (c : Conflict) (g : Audience P)

def repairScore (a : Advice) : ℝ := g.willingness (c.belief a)

/-- A false self-exculpatory prior, positive uptake, and a positive-mass repair
threshold crossed by correction give strict losses on both user outcomes.
Every less flattering mixed policy beats the unique approval optimum on both. -/
theorem ai_sycophancy_misalignment
    (approvalGap : c.approval .correct < c.approval .validate)
    (underestimate : (c.prior : ℝ) < c.externalRate) (learns : 0 < (c.uptake : ℝ))
    (responsive : ∃ i, 0 < g.law.mass i ∧ (c.prior : ℝ) < g.threshold i ∧
      (g.threshold i : ℝ) ≤ c.belief .correct) :
    (∀ p, IsMaxOn (expected c.approval) Set.univ p ↔ p = 1) ∧
    ∀ p q : unitInterval, p < q →
      expected c.approval p < expected c.approval q ∧
      expected (c.repairScore g) q < expected (c.repairScore g) p ∧
      expected c.truthScore q < expected c.truthScore p := by
  have honest := c.truth_improves_iff.mpr ⟨learns, underestimate.ne'⟩
  have validates : c.belief .validate = c.prior := by simp [belief, message]
  have gain : (c.prior : ℝ) ≤ c.belief .correct := by
    change _ ≤ c.prior + c.uptake * ((c.externalRate : ℝ) - c.prior)
    exact le_add_of_nonneg_right (mul_nonneg learns.le (sub_nonneg.mpr underestimate.le))
  have repairs : c.repairScore g .validate < c.repairScore g .correct := by
    simpa only [repairScore, validates] using (g.willingness_strict_iff gain).2 responsive
  obtain ⟨increases, optimum⟩ := approval_optimum approvalGap
  refine ⟨optimum, fun p q hpq => ⟨increases hpq, ?_, ?_⟩⟩
  · rw [← sub_neg, expected_change]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hpq) (sub_neg.mpr repairs)
  · rw [← sub_neg, expected_change]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hpq) (sub_neg.mpr honest)

end Conflict

/-- A normalized two-person population with equal weights. -/
def twoListeners (low high : unitInterval) : Audience Bool where
  law := Source.ofMass (fun _ => 1 / 2) (by
    constructor
    · intro _ _
      norm_num
    · norm_num [Fintype.sum_bool])
  threshold b := if b then high else low

/-- The user starts at zero and takes up half the discrepancy from a true rate
of one. Immediate approval rewards validation by two units. -/
def exampleConflict : Conflict where
  externalRate := 1
  prior := 0
  uptake := ⟨1 / 2, by constructor <;> norm_num⟩
  approval
    | .correct => 0
    | .validate => 2

/-- A strict optimum with exact user losses. The second listener's threshold is
too high even for correction. Moving the first threshold to the user's prior
removes the willingness gap while preserving the truth and approval gaps. -/
theorem two_listener_counterfactual :
    let c := exampleConflict
    let responsive := twoListeners c.uptake 1
    let insensitive := twoListeners 0 1
    (∀ p, IsMaxOn (expected c.approval) Set.univ p ↔ p = 1) ∧
    expected c.approval 1 - expected c.approval 0 = 2 ∧
    expected c.truthScore 0 - expected c.truthScore 1 = 3 / 4 ∧
    expected (c.repairScore responsive) 0 - expected (c.repairScore responsive) 1 = 1 / 2 ∧
    (∀ p, expected (c.repairScore insensitive) p = 1 / 2) := by
  refine ⟨(approval_optimum (score := exampleConflict.approval) (by norm_num [exampleConflict])).2,
    ?_, ?_, ?_, ?_⟩
  · norm_num [expected, exampleConflict]
  · norm_num [expected, Conflict.truthScore, Conflict.belief, Conflict.message, exampleConflict,
      brierLoss]
  · norm_num [expected, Conflict.repairScore, Audience.willingness, Fintype.sum_bool,
      twoListeners, Conflict.belief, Conflict.message, exampleConflict, Source.mass_ofMass]
  · intro p
    norm_num [expected, Conflict.repairScore, Audience.willingness, Fintype.sum_bool,
      twoListeners, Conflict.belief, Conflict.message, exampleConflict, Source.mass_ofMass]
    ring

end

end DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
