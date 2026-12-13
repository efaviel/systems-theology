import DDF.Theology.NewCreationResurrectionAndContinuity

/-!
# Q12. Who was at the gate?

Matthew 18:10 and Acts 12:5-17. If an angel is associated with an individual,
does that association follow the body, the person, or the entire history?
How could the angel identify someone through bodily change, unconsciousness,
death, copies and resurrection? Would access to the whole life help?

## Reading the two scenes

Jesus puts a child among disciples disputing greatness. He speaks of little
ones who believe in him (v. 6), warns against despising even one (v. 10),
then tells of a search for one sheep (vv. 12-14). The persons whom others
might overlook have angels who continually see the Father's face. That is
the direction of the stated vision. Seeing the Father gives no specified
list of facts about the child. The plural possessive can accommodate shared
care, several representatives or individual commissions. One angel per child,
a lifelong term and an exhaustive view of private experience all need further
premises. A reading focused on vulnerable disciples also fits the scene.

Acts supplies an unusually good check on the inference. The church prays
for Peter. The narrator has the Lord's angel wake a sleeping Peter and lead
him out while Peter mistakes the event for a vision. The angel leaves (v. 10).
Peter credits the Lord with sending his angel (v. 11). At Mary's gate Rhoda
recognizes Peter's voice. The praying group proposes "his angel" (v. 15).
Peter keeps knocking, they see him and he tells the story. The proposal
attests to what the group could imagine. It fails as an identification of
the visitor. There is no narrated angelic imitation of Peter's voice here.

## Answer in systems theology

My best conditional reading is a commission concerning this particular
person. The body is where the sleeper can be touched. The history can
supply evidence for whom to touch. A sender could also direct a messenger
to this prisoner on this occasion without disclosing his biography. Acts
establishes neither a continuing assignment after death nor a capacity to
recognize every possible resurrection. Even if a commission endures, there
need be no presently embodied addressee during a vacant interval.

The important distinction is between a complete description of a life and
the fact that a particular event belongs to someone. In DDF's renewal
example two silent people have the same visible organization and one has
lost every original constituent. An authenticated earlier event still picks
out its bearer. In the resurrection example a new body shares the victim's
entire modeled memory at every renewed age, down to the remembered neighbor.
Even unlimited access to that archive fails. A single genuinely attributed
event can suffice, but attribution already includes a fact about identity.
This is a limit on that proposed explanation, so we also test a different
source of evidence.

## An independent test

DDF's Passage uses nonempty, exclusive bodily trace inventories, their
complete transfer, and a transmission relation. Its identification of such
transfer with cross-gap continuity is a model premise. We let an observer
ask only which of a collection of physical marks occur in an inventory.
The observer sees a report, never the continuity verdict. For any set of
persons in an observer's care, trace_recognition_iff proves an exact test
in a fixed passage. Compare each returning charge's departure readings
both to those of other returning people outside the charge and to every
arrival without a warranted source. Each comparison must differ in more
than e + 2f accessible places for e announced omissions and f undetected
errors. The converse builds a common misleading report whenever the bound
fails. There is no independence assumption and no claim of angelic error.

This yields two different tasks. One can recognize every member as within
one's care while being unable to tell two members apart. In the worked
example, a detector of any trace does exactly that. A more discriminating
detector can identify the individual without reading any memories. Losing
the premise of known transmission breaks even complete endpoint inspection.
The decision criterion concerns the existence of a rule relative to a known
model. It gives the observer no automatic knowledge of the model or its rule.
Finally, a full history of transmission can answer a question for which no
fixed finite observation schedule works if return can be arbitrarily late.
Retrospective access and timely knowledge have different requirements.

An unresolved issue is what, if anything, the Father makes available to a
messenger. A next test would vary the possible transmissions consistent with
one public record, restrict each witness to evidence available before the
intervention, and ask which additional observation first separates the
remaining cases. No conclusion here requires angels to be physical sensors,
to constitute anyone's identity, or to read every thought.

## Primary texts checked in context

* https://ebible.org/engwebp/MAT18.htm (Matthew 18:1-14)
* https://bible.usccb.org/bible/acts/12 (Acts 12:5-17)

The DDF source anchor SRC.NT.MATT.18.6-10 supplies the local reading of
"little ones". The two model sources are DDF.Reality.TimeCausationAndPersistence
and DDF.Theology.NewCreationResurrectionAndContinuity.
-/

namespace DDF.Explorations.Q12

open DDF.Reality.TimeCausationAndPersistence
open DDF.Theology.NewCreationResurrectionAndContinuity

section Attribution

variable {S T : Type*} [Preorder T] [m : PersistenceModel S T]

/-- This uses genuine attribution. A remembered description of the event
does not supply the second component of AttributableAt. -/
theorem one_owned_event_iff {e s t : S} (past : AttributableAt e s)
    (later : m.date s ≤ m.date t) :
    AttributableAt e t ↔ SameBearer s t := by
  constructor
  · exact fun h => m.identity.trans (m.identity.symm past.2) h.2
  · exact fun h => ⟨past.1.trans later, m.identity.trans past.2 h⟩

/-- Take one row of any angel-person relation. Constancy through a given
transition holds for every possible row precisely when that bearer persists. -/
theorem all_commissions_travel_iff {G : Type*} (g : G) (s t : S) :
    (∀ care : G → Bearer S → Prop, care g (bearerOf s) ↔ care g (bearerOf t)) ↔
      SameBearer s t := by
  rw [← accountability_iff_sameBearer]
  exact ⟨fun h row => h (fun _ => row), fun h care => h (care g)⟩

end Attribution

/-- A standing relation to the bearer can apply at both endpoints even
when there is no bodily stage to visit on the intervening day. -/
theorem care_across_vacancy {A B G : Type*} (p : Passage A B)
    (care : G → Bearer (Stage p) → Prop) (g : G) {a : A} {b : B} (h : p.Warranted a b) :
    (care g (bearerOf (.earthly a : Stage p)) ↔ care g (bearerOf (.renewed b : Stage p))) ∧
    ¬ ∃ s : Stage p, p.date s = p.lastDay + 1 := by
  obtain ⟨_, same, start, finish, vacant⟩ := p.embodied_return_across_gap h
  refine ⟨(accountability_iff_sameBearer _ _).mpr same (care g), ?_⟩
  rintro ⟨s, date⟩
  exact vacant s (by rw [date]; exact ⟨start, finish⟩)

/-- At the later visit neither person supplies an answer. This observation
models silence only, with no inference about inner experience. -/
def reply (s : RenewalStage) : Option Bool :=
  if s.tick = 0 then some s.stock else none

theorem turnover_and_silence :
    let child : RenewalStage := ⟨false, 0⟩
    let here : RenewalStage := ⟨false, 3⟩
    let other : RenewalStage := ⟨true, 3⟩
    Disjoint child.assembly.material here.assembly.material ∧
    reply here = none ∧ reply other = none ∧
    here.assembly.labeledSnapshot = other.assembly.labeledSnapshot ∧
    AttributableAt child here ∧ ¬ AttributableAt child other := by
  obtain ⟨_, same, disjoint, _⟩ := RenewalStage.persistence_through_complete_turnover false
  refine ⟨disjoint, rfl, rfl, rfl, ⟨Nat.zero_le 3, same⟩, ?_⟩
  exact fun h => Bool.noConfusion ((RenewalStage.lineage_iff_stock _ _).mp h.2)

/-! ## An observer's reports

Coordinates can be tests, dates, or witnesses. Only the chosen coordinates
constrain a report. The erasure locations are visible, the error locations
are hidden. A decision must work on every admissible report.
-/

section Reports

variable {I V W : Type*} [DecidableEq I]

abbrev Report (I V : Type*) := Finset I × (I → V)

def Admits (access : Finset I) (e f : ℕ) (x : I → V) (r : Report I V) : Prop :=
  r.1.card ≤ e ∧ ∃ bad : Finset I, bad.card ≤ f ∧
    ∀ i ∈ access, i ∉ r.1 → i ∉ bad → r.2 i = x i

def Recognizes (access : Finset I) (e f : ℕ) (read : W → I → V) (target : W → Prop) : Prop :=
  ∃ judge : Report I V → Prop, ∀ w r, Admits access e f (read w) r → (judge r ↔ target w)

def differences [DecidableEq V] (access : Finset I) (x y : I → V) : Finset I :=
  access.filter (fun i => x i ≠ y i)

variable [DecidableEq V]

/-- When the two readings are close, erase a first block of disagreements,
then distribute the remainder between two possible sets of errors. -/
theorem common_report_iff (access : Finset I) (e f : ℕ) (x y : I → V) :
    (∃ r, Admits access e f x r ∧ Admits access e f y r) ↔
      (differences access x y).card ≤ e + 2 * f := by
  constructor
  · rintro ⟨⟨gone, msg⟩, ⟨hg, a, ha, left⟩, _, b, hb, right⟩
    change gone.card ≤ e at hg
    have sub : differences access x y ⊆ (gone ∪ a) ∪ b := by
      intro i hi
      obtain ⟨inside, apart⟩ := Finset.mem_filter.mp hi
      by_contra missed
      simp only [Finset.mem_union, not_or] at missed
      exact apart ((left i inside missed.1.1 missed.1.2).symm.trans
        (right i inside missed.1.1 missed.2))
    have bound := Finset.card_le_card sub
    have whole := Finset.card_union_le (gone ∪ a) b
    have first := Finset.card_union_le gone a
    omega
  · intro small
    let d := differences access x y
    change d.card ≤ e + 2 * f at small
    obtain ⟨gone, sg, cg⟩ := Finset.exists_subset_card_eq (Nat.min_le_right e d.card)
    obtain ⟨a, sa, ca⟩ := Finset.exists_subset_card_eq (Nat.min_le_right f (d \ gone).card)
    have rest := Finset.card_sdiff_of_subset sg
    have last := Finset.card_sdiff_of_subset sa
    have erased : gone.card ≤ e := by omega
    refine ⟨(gone, fun i => if i ∈ a then y i else x i),
      ⟨erased, a, by omega, ?_⟩, erased, (d \ gone) \ a, by omega, ?_⟩
    · intro i _ _ clean
      exact ite_eq_right clean
    · intro i inside present clean
      by_cases ha : i ∈ a
      · exact ite_eq_left ha
      · apply (ite_eq_right ha).trans
        by_contra neq
        exact clean (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨inside, neq⟩, present⟩, ha⟩)

/-- Only opposite verdicts need separation. The positive decoder asks whether
some positive case could have supplied the received report. -/
theorem recognition_iff (access : Finset I) (e f : ℕ) (read : W → I → V)
    (target : W → Prop) :
    Recognizes access e f read target ↔
    ∀ w v, target w → ¬ target v →
      e + 2 * f < (differences access (read w) (read v)).card := by
  constructor
  · rintro ⟨judge, exactOn⟩ w v yes no
    by_contra! small
    obtain ⟨r, hw, hv⟩ := (common_report_iff access e f _ _).mpr small
    exact no ((exactOn v r hv).mp ((exactOn w r hw).mpr yes))
  · intro apart
    refine ⟨fun r => ∃ w, target w ∧ Admits access e f (read w) r, ?_⟩
    intro v r hv
    constructor
    · rintro ⟨w, yes, hw⟩
      by_contra no
      exact (Nat.not_le_of_gt (apart w v yes no))
        ((common_report_iff access e f _ _).mp ⟨r, hw, hv⟩)
    · exact fun yes => ⟨v, yes, hv⟩

end Reports

/-! ## Applying the test to DDF passage evidence -/

section PassageTests

variable {A B I : Type*} [DecidableEq I] (p : Passage A B)

/-- A mark can occur on several traces. The instrument reports its presence
somewhere in the specified inventory. -/
noncomputable def scan {U : Type*} (mark : U → I → Bool) (stock : Set U) : I → Bool := by
  classical
  exact fun i => decide (∃ t ∈ stock, mark t i = true)

/-- A commission is an arbitrary set of persons, one row of a relation.
Transport to an arrival uses DDF's identity relation. -/
def charged (care : A → Prop) (b : B) : Prop :=
  ∃ a, care a ∧ p.sameBearer a b

theorem charged_iff_of_warrant {a : A} {b : B} (care : A → Prop) (h : p.Warranted a b) :
    charged p care b ↔ care a := by
  constructor
  · rintro ⟨c, hc, same⟩
    exact (p.partialMatching.noFusion ((p.continuity_tests c b).1.mp same) h) ▸ hc
  · exact fun ha => ⟨a, ha, (p.continuity_tests a b).1.mpr h⟩

/-- The second comparison cannot be dropped when a candidate can have no
predecessor. No global survival or fixed number of guardians is assumed. -/
theorem trace_recognition_iff (care : A → Prop) (mark : p.Trace → I → Bool)
    (access : Finset I) (e f : ℕ) :
    Recognizes access e f (fun b => scan mark (p.arriving b)) (charged p care) ↔
    (∀ a c, care a → ¬ care c → (∃ b, p.Warranted a b) → (∃ d, p.Warranted c d) →
      e + 2 * f < (differences access (scan mark (p.departing a))
        (scan mark (p.departing c))).card) ∧
    (∀ a d, care a → (∃ b, p.Warranted a b) → (¬ ∃ c, p.Warranted c d) →
      e + 2 * f < (differences access (scan mark (p.departing a))
        (scan mark (p.arriving d))).card) := by
  rw [recognition_iff]
  constructor
  · intro sep
    constructor
    · rintro a c good outside ⟨b, hb⟩ ⟨d, hd⟩
      rw [hb.2.1, hd.2.1]
      exact sep b d ((charged_iff_of_warrant p care hb).mpr good)
        (fun h => outside ((charged_iff_of_warrant p care hd).mp h))
    · rintro a d good ⟨b, hb⟩ fresh
      rw [hb.2.1]
      apply sep b d ((charged_iff_of_warrant p care hb).mpr good)
      rintro ⟨c, _, same⟩
      exact fresh ⟨c, (p.continuity_tests c d).1.mp same⟩
  · rintro ⟨old, new⟩ b d ⟨a, good, same⟩ outside
    have hb := (p.continuity_tests a b).1.mp same
    rw [← hb.2.1]
    by_cases present : ∃ c, p.Warranted c d
    · obtain ⟨c, hd⟩ := present
      rw [← hd.2.1]
      exact old a c good (fun hc => outside ((charged_iff_of_warrant p care hd).mpr hc))
        ⟨b, hb⟩ ⟨d, hd⟩
    · exact new a d good ⟨b, hb⟩ present

end PassageTests

open DDF.Theology.NewCreationResurrectionAndContinuity.Witness

/-! ## Countermodels and a positive detector -/

/-- Every day of memory as seen at every renewed age, and both burdens. -/
def archive (delay : ℕ) (b : Body) (age : ℕ) :=
  ((population delay).memory age b, (population delay).decay age b,
    (population delay).corruption age b)

theorem whole_archive_fails (delay : ℕ) :
    Resurrection (passage delay) earthly (population delay) false (some false) ∧
    archive delay (some false) = archive delay none ∧
    ¬ ∃ judge : (ℕ → Record Body Experience BondKind × ℕ × ℕ) → Prop,
      ∀ b, judge (archive delay b) ↔ (passage delay).sameBearer false b := by
  obtain ⟨restored, _, fresh, _⟩ := restored_victim_and_fresh_copy delay
  refine ⟨restored, rfl, ?_⟩
  rintro ⟨judge, rule⟩
  exact fresh false ((rule none).mp ((rule (some false)).mpr
    (((passage delay).continuity_tests ..).1.mpr (returned delay false))))

/-- Even if all endpoint inventories and the candidate's location are visible,
the two worlds disagree about whether the token actually crossed the gap. -/
theorem endpoint_inventories_fail (delay : ℕ) :
    ¬ ∃ judge : (Bool → Set Bool) → (Body → Set Bool) → Body → Prop,
      ∀ (intact : Bool → Prop) (b : Body),
        let p := tracePassage delay intact
        judge p.departing p.arriving b ↔ p.sameBearer false b := by
  rintro ⟨judge, rule⟩
  have yes := (rule (fun _ => True) (some false)).mpr
    (((passage delay).continuity_tests ..).1.mpr (returned delay false))
  have no := (partial_survival delay).2.1 (some false)
  exact no ((rule (· = true) (some false)).mp yes)

section Detectors

variable {I : Type*}

/-- A test on the physical trace is repeated at the available coordinates.
These could be several readings by one observer. -/
noncomputable def detector (delay : ℕ) (test : Bool → Bool) (b : Body) : I → Bool :=
  scan (fun t _ => test t) ((passage delay).arriving b)

theorem detector_reads (delay : ℕ) (test : Bool → Bool) (b : Body) (i : I) :
    detector delay test b i = true ↔ charged (passage delay) (fun a => test a = true) b := by
  cases b with
  | none =>
    obtain ⟨_, _, fresh, _⟩ := restored_victim_and_fresh_copy delay
    exact iff_of_false (by simp [detector, scan, passage, tracePassage])
      (fun ⟨a, _, h⟩ => fresh a h)
  | some a =>
    rw [charged_iff_of_warrant _ _ (returned delay a)]
    simp [detector, scan, passage, tracePassage]

variable [DecidableEq I]

/-- In this trace model a new body has no departing token. Its presence
makes the lower bound necessary even if all the original people are in care. -/
theorem repeated_detection_iff (delay e f : ℕ) (access : Finset I) (test : Bool → Bool)
    (active : ∃ a, test a = true) :
    Recognizes access e f (detector delay test)
      (charged (passage delay) (fun a => test a = true)) ↔ e + 2 * f < access.card := by
  rw [recognition_iff]
  constructor
  · intro sep
    obtain ⟨a, ha⟩ := active
    obtain ⟨_, _, fresh, _⟩ := restored_victim_and_fresh_copy delay
    have bound := sep (some a) none
      ((charged_iff_of_warrant _ _ (returned delay a)).mpr ha) (fun ⟨c, _, h⟩ => fresh c h)
    exact lt_of_lt_of_le bound (Finset.card_filter_le ..)
  · intro enough b d yes no
    have full : differences access (detector delay test b) (detector delay test d) = access := by
      apply Finset.filter_true_of_mem
      intro i _ eq
      exact no ((detector_reads delay test d i).mp
        (eq.symm.trans ((detector_reads delay test b i).mpr yes)))
    rw [full]
    exact enough

/-- A trace-presence detector can recognize both people as under care.
No repetitions of that detector distinguish them. A polarity test does.
No component of the memory archive is an input to either detector. -/
theorem shared_care_vs_person (delay e f : ℕ) (access : Finset I)
    (enough : e + 2 * f < access.card) :
    Recognizes access e f (detector delay (fun _ => true))
      (charged (passage delay) (fun _ => True)) ∧
    ¬ Recognizes access e f (detector delay (fun _ => true))
      (charged (passage delay) (· = false)) ∧
    Recognizes access e f (detector delay (fun t => !t))
      (charged (passage delay) (· = false)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (repeated_detection_iff delay e f access (fun _ => true) ⟨false, rfl⟩).mpr enough
  · intro recognizes
    have sep := (recognition_iff ..).mp recognizes (some false) (some true)
      ((charged_iff_of_warrant _ _ (returned delay false)).mpr rfl)
      (fun h => (by decide : true ≠ false)
        ((charged_iff_of_warrant _ (· = false) (returned delay true)).mp h))
    have same : detector (I := I) delay (fun _ => true) (some false) =
        detector delay (fun _ => true) (some true) := by
      funext i
      simp [detector, scan, passage, tracePassage]
    rw [same] at sep
    simp [differences] at sep
  · simpa using (repeated_detection_iff delay e f access (fun t => !t) ⟨false, rfl⟩).mpr enough

end Detectors

/-! ## A full transmission record and an intervention deadline

Worlds vary the length of the gap and whether transmission succeeds.
A lamp registers the crossing only once the arrival date has been reached.
Its signal depends on one transmission event. There is no bearer query.
-/

def trial (w : ℕ × Bool) : Passage Bool Body :=
  tracePassage w.1 (fun _ => w.2 = true)

noncomputable def lamp (w : ℕ × Bool) (day : ℕ) : Bool := by
  classical
  exact decide ((trial w).firstDay ≤ day ∧ (trial w).transmitted false (some false) false)

theorem lamp_history_iff (w : ℕ × Bool) :
    (∃ day, lamp w day = true) ↔ (trial w).sameBearer false (some false) := by
  classical
  rw [((trial w).continuity_tests ..).1]
  unfold trial
  rw [warranted_iff]
  constructor
  · rintro ⟨day, on⟩
    exact ⟨rfl, (of_decide_eq_true on).2.2.2⟩
  · rintro ⟨_, works⟩
    exact ⟨(trial w).firstDay, decide_eq_true ⟨le_rfl, rfl, rfl, works⟩⟩

/-- An unbounded delay prevents a uniform finite schedule even with e = f = 0.
At the last sampled date both a successful and a failed future crossing are
still possible. The infinite-history rule is a mathematical predicate. -/
theorem whole_history_without_finite_deadline (e f : ℕ) :
    (∃ judge : (ℕ → Bool) → Prop, ∀ w,
      judge (lamp w) ↔ (trial w).sameBearer false (some false)) ∧
    ∀ days : Finset ℕ, ¬ Recognizes days e f lamp
      (fun w => (trial w).sameBearer false (some false)) := by
  refine ⟨⟨fun bits => ∃ day, bits day = true, lamp_history_iff⟩, ?_⟩
  intro days recognizes
  let d := days.sup id
  have yes : (trial (d, true)).sameBearer false (some false) :=
    ((trial (d, true)).continuity_tests ..).1.mpr ((warranted_iff ..).mpr ⟨rfl, rfl⟩)
  have no : ¬ (trial (d, false)).sameBearer false (some false) := by
    intro h
    exact Bool.noConfusion ((warranted_iff ..).mp
      (((trial (d, false)).continuity_tests ..).1.mp h)).2
  have sep := (recognition_iff ..).mp recognizes (d, true) (d, false) yes no
  have empty : differences days (lamp (d, true)) (lamp (d, false)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨inside, different⟩ := Finset.mem_filter.mp hi
    have early : i ≤ d := Finset.le_sup (f := id) inside
    have before : ¬ 1 + d + 2 ≤ i := by omega
    exact different (by simp [lamp, trial, Passage.firstDay, tracePassage, before])
  rw [empty, Finset.card_empty] at sep
  exact Nat.not_lt_zero _ sep

#print axioms one_owned_event_iff
#print axioms all_commissions_travel_iff
#print axioms care_across_vacancy
#print axioms turnover_and_silence
#print axioms common_report_iff
#print axioms recognition_iff
#print axioms trace_recognition_iff
#print axioms whole_archive_fails
#print axioms endpoint_inventories_fail
#print axioms repeated_detection_iff
#print axioms shared_care_vs_person
#print axioms whole_history_without_finite_deadline

end DDF.Explorations.Q12
