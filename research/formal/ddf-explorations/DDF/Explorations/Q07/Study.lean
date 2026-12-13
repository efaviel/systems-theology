import DDF.Rivals.MolinismAndMiddleKnowledge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Q07. Where did the world in which David was betrayed at Keilah go?

What status can a fully knowable unrealized history have? Does a definite answer
require another real subject, a computation, direct acquaintance, one unique
outcome in every detail, or only particular invariants? Can the answer itself
prevent the event? Read 1 Samuel 23:7-13 together with Matthew 11:20-24.

My answer is that the betrayed David need never have come to be. The very people
David had just rescued could have handed him over. The Lord's answer can be true
of those people under the threatened conditions and become one of the reasons
those conditions never obtained. The person to whom God showed mercy was the
David who heard and left. Nothing in that reading calls for a second David to
suffer somewhere else, or for Keilah to bear the guilt of an accomplished
betrayal. A complete history can be given as a conditional description even when
no occurrence instantiates it. A description also need not be complete for an
answer to be definite.

The text distinguishes Saul's preparations, the two replies, flight, a report
reaching Saul, and the abandoned expedition. I read the replies conditionally on
David's remaining available. That condition is inferred from the narrative.
A report of settled intentions is another reading. Crucially David already knew
of Saul's plan in v. 9. Suppressing the reply and making David stay are different
interventions. We can see what the reply averted *if he otherwise would have
stayed*. We cannot read that last fact off his flight. In the model even a report
too late to stop Saul can accompany an exit early enough to avert delivery.

I use DDF's two-stage creaturely response structure as a projection of a clock
and a collective decision. A plan here indexes a circumstance. I do not assume
that every index is decreed, or adopt the Molinist account of explanatory
priority by using this structure. The quorum, independent local choices, travel
times, ties settled in favor of exit, successful reception, and the policy of
leaving on warning are hypotheses. Scripture supplies no voting procedure.
A minimum over the local choices can settle the city's act while leaving every
named representative unsettled. Even exhaustive knowledge of the resulting
response table would then lose their identities. If one adds the requirement
that *each* full profile be encountered in an enactment, the least number of
enactment slots is exactly two to the number of wards. This counts occasions,
not conscious subjects. It is the cost of an extra premise. Disagreement among
completions would require a narrower antecedent,
an additional ground, or a weaker claim. No proof below explains God's way of
knowing, shows that He computes, rules out direct acquaintance, or licenses
every possible conditional of creaturely freedom.

The further difficulty is evidence. Even an adaptive investigation with access
to its entire sequence of outcomes can certify an affirmative monotone response
only from a positive observation that transfers to the question. All-successful
prevention removes exactly that evidence. In the clock model with known travel
times, open launch and unknown support, the conditional is learnable from
outcomes exactly when at least one trial leaves David exposed at the encounter.
This is a limit on inference, never a reason to expose him. The warning itself
remains testimony with its own claim on trust. In Matthew the works, recipients and consequences
must be kept together. Tyre and Sidon would have repented. Sodom would have
endured until that day. The latter claim alone does not specify how. The
comparison in judgment confronts towns that actually received much and did
not repent. A rule ordering exposures within a town cannot supply Jesus' claims
from observations in other towns. A prophetic rebuke need not be an experiment.

The remaining work is to justify which circumstances really preserve the same
agents and practical options. A useful next test would restrict the jointly
available choices by independently attested commitments, then recompute the
minimum over that smaller set. The example of correlated choices shows why.

Primary texts (USCCB, NABRE)
* https://bible.usccb.org/bible/1samuel/23 (vv. 5-13)
* https://bible.usccb.org/bible/matthew/11?2= (vv. 20-24)

DDF connections include CCF.trace, enacts_iff_actualize, providence_and_sovereignty,
and ModalAndOntology.no_functional_of_fiber_separation. Compare the distinction
between a determining basis and explanatory priority in MolinismAndMiddleKnowledge.grounding_hinge.
-/

namespace DDF.Explorations.Q07

open DDF.Rivals.MolinismAndMiddleKnowledge
open DDF.Foundations.ModalAndOntology (no_functional_of_fiber_separation)

/-! ## Two recipients of news and two deadlines -/

inductive Plan
  | stay
  | leave (time : ℕ)
  deriving DecidableEq

structure Clock where
  launch : ℕ
  lastLaunch : ℕ
  travel : ℕ
  relay : ℕ

/-- The messenger reports departure to Saul. Arrival of the report at launch
time still suffices for cancellation. The same rule applies to every council. -/
def goes (c : Clock) : Plan → Bool
  | .stay => decide (c.launch ≤ c.lastLaunch)
  | .leave d => decide (c.launch ≤ c.lastLaunch ∧ c.launch < d + c.relay)

/-- Presence at the scheduled encounter, even if the trip is cancelled. -/
def present (c : Clock) : Plan → Bool
  | .stay => true
  | .leave d => decide (c.launch + c.travel < d)

def responses (c : Clock) (quorum support : ℕ) : CCF Plan Bool Bool where
  first := goes c
  second p trip := trip && present c p && decide (quorum ≤ support)

def surrender (c : Clock) (q v : ℕ) (p : Plan) : Bool :=
  ((responses c q v).trace p).2

/-- A messenger can be too late to turn Saul back, yet departure can still
prevent surrender. Its deadline is independent of the relay lag. -/
theorem surrender_iff (c : Clock) (q v : ℕ) (p : Plan) :
    surrender c q v p = true ↔
    c.launch ≤ c.lastLaunch ∧ q ≤ v ∧ present c p = true := by
  cases p <;> simp [surrender, CCF.trace, responses, goes, present]
  omega

theorem late_report (c : Clock) (q v d : ℕ) (ready : c.launch ≤ c.lastLaunch)
    (late : c.launch < d + c.relay) (gone : d ≤ c.launch + c.travel) :
    (responses c q v).trace (.leave d) = (true, false) := by
  simp [CCF.trace, responses, goes, present, ready, late, Nat.not_lt.mpr gone]

/-- Both answers hold in a feasible circumstance. No actualized history at the
timely departure contains a surrender, even allowing an arbitrary first act. -/
theorem known_without_enactment (c : Clock) (q v d : ℕ)
    (ready : c.launch ≤ c.lastLaunch) (count : q ≤ v) (early : d + c.relay ≤ c.launch) :
    let t := responses c q v
    MiddleKnowledge t (.first .stay true) ∧
    MiddleKnowledge t (.second .stay true true) ∧
    Feasible t (some (.stay, true, true)) ∧
    Enacts t (some (.leave d)) (some (.leave d, false, false)) ∧
    ¬ ∃ p trip, Enacts t (some (.leave d)) (some (p, trip, true)) := by
  intro t
  have stay : t.trace .stay = (true, true) := by
    simp [t, responses, CCF.trace, goes, present, ready, count]
  have leave : t.trace (.leave d) = (false, false) := by
    simp [t, responses, CCF.trace, goes, Nat.not_lt.mpr early]
  refine ⟨congrArg Prod.fst stay, ?_, ?_, ?_, ?_⟩
  · simp [MiddleKnowledge, t, responses, present, count]
  · exact ((providence_and_sovereignty t).2 _).mpr
      ⟨some .stay, (enacts_iff_actualize ..).mpr (by simp [actualize, stay])⟩
  · exact (enacts_iff_actualize ..).mpr (by simp [actualize, leave])
  · rintro ⟨p, trip, he⟩
    have h := (enacts_iff_actualize ..).mp he
    simp [actualize, leave] at h

/-- The addressee acts on the second answer if he receives it. The unassisted
plan may already be flight. A channel failure changes access alone. -/
def act (fallback : Plan) (d : ℕ) (received word : Bool) : Plan :=
  if received && word then .leave d else fallback

def afterReply (c : Clock) (q v : ℕ) (fallback : Plan) (d : ℕ) (received : Bool) : Bool :=
  surrender c q v (act fallback d received (surrender c q v .stay))

theorem reply_pivotal_iff (c : Clock) (q v : ℕ) (fallback : Plan) (d : ℕ) :
    (afterReply c q v fallback d false = true ∧ afterReply c q v fallback d true = false) ↔
    c.launch ≤ c.lastLaunch ∧ q ≤ v ∧ present c fallback = true ∧ d ≤ c.launch + c.travel := by
  change (surrender c q v fallback = true ∧ _) ↔ _
  rw [surrender_iff]
  constructor
  · rintro ⟨⟨ready, count, here⟩, saved⟩
    have yes := (surrender_iff c q v .stay).mpr ⟨ready, count, rfl⟩
    refine ⟨ready, count, here, le_of_not_gt fun late => ?_⟩
    have lost := (surrender_iff c q v (.leave d)).mpr
      ⟨ready, count, by simp [present, late]⟩
    simp [afterReply, act, yes, lost] at saved
  · rintro ⟨ready, count, here, early⟩
    have yes := (surrender_iff c q v .stay).mpr ⟨ready, count, rfl⟩
    refine ⟨⟨ready, count, here⟩, ?_⟩
    rw [afterReply, yes]
    change surrender c q v (.leave d) = false
    simp [surrender, CCF.trace, responses, present, Nat.not_lt.mpr early]

/-- Replace the conditional by a public prediction of the outcome *after*
hearing that very prediction. The obstruction is exactly successful prevention. -/
theorem no_literal_forecast_iff (c : Clock) (q v : ℕ) (fallback : Plan) (d : ℕ) :
    (¬ ∃ b : Bool, surrender c q v (act fallback d true b) = b) ↔
    (afterReply c q v fallback d false = true ∧ afterReply c q v fallback d true = false) := by
  rw [reply_pivotal_iff]
  have flip (f : Bool → Bool) : (¬ ∃ b, f b = b) ↔ f false = true ∧ f true = false := by
    simp only [Bool.exists_bool]
    cases f false <;> cases f true <;> decide
  rw [flip (fun b => surrender c q v (act fallback d true b))]
  change (surrender c q v fallback = true ∧ surrender c q v (.leave d) = false) ↔ _
  rw [Bool.eq_false_iff, ne_eq, surrender_iff, surrender_iff,
    show present c (.leave d) = true ↔ c.launch + c.travel < d by simp [present]]
  constructor
  · rintro ⟨⟨ready, count, here⟩, stops⟩
    exact ⟨ready, count, here, le_of_not_gt fun late => stops ⟨ready, count, late⟩⟩
  · rintro ⟨ready, count, here, early⟩
    exact ⟨⟨ready, count, here⟩, fun h => Nat.not_lt.mpr early h.2.2⟩

/-- Both scenarios contain the same affirmative answer, departure, and cancelled
trip. They differ over whether receiving the answer made the difference. -/
theorem same_flight_different_dependence (c : Clock) (q v d : ℕ)
    (ready : c.launch ≤ c.lastLaunch) (count : q ≤ v) (early : d + c.relay ≤ c.launch) :
    let word := surrender c q v .stay
    word = true ∧ act .stay d true word = act (.leave d) d true word ∧
    goes c (act .stay d true word) = false ∧
    afterReply c q v .stay d false = true ∧ afterReply c q v (.leave d) d false = false := by
  have yes := (surrender_iff c q v .stay).mpr ⟨ready, count, rfl⟩
  have gone : ¬ c.launch + c.travel < d := by omega
  refine ⟨yes, by simp [act, yes], ?_, yes, ?_⟩
  · simp [act, yes, goes, Nat.not_lt.mpr early]
  · change surrender c q v (.leave d) = false
    simp [surrender, CCF.trace, responses, present, gone]

/-! ## One city, many distinct choices -/

variable {n : ℕ}

/-- Each ward has two possible representatives. Their contributions to the
collective decision need not agree. A profile specifies each ward's choice. -/
def total (weight : Fin n → Bool → ℕ) (profile : Fin n → Bool) : ℕ :=
  ∑ i, weight i (profile i)

def floorScore (weight : Fin n → Bool → ℕ) : ℕ :=
  ∑ i, min (weight i false) (weight i true)

theorem floor_le (weight : Fin n → Bool → ℕ) (profile : Fin n → Bool) :
    floorScore weight ≤ total weight profile := by
  apply Finset.sum_le_sum
  intro i _
  cases profile i
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem floor_attained (weight : Fin n → Bool → ℕ) :
    ∃ x, total weight x = floorScore weight := by
  refine ⟨fun i => decide (weight i true ≤ weight i false), ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : weight i true ≤ weight i false
  · simp [h]
  · simp [h, min_eq_left (le_of_not_ge h)]

/-- The exact margin required for a definite affirmative over all independent
profiles. Necessity uses attainability of the joint minimum. -/
theorem certain_surrender_iff (c : Clock) (q : ℕ) (weight : Fin n → Bool → ℕ) :
    (∀ x, surrender c q (total weight x) .stay = true) ↔
    c.launch ≤ c.lastLaunch ∧ q ≤ floorScore weight := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := floor_attained weight
    have a := (surrender_iff ..).mp (h x)
    exact ⟨a.1, hx ▸ a.2.1⟩
  · rintro ⟨ready, count⟩ x
    exact (surrender_iff ..).mpr ⟨ready, count.trans (floor_le weight x), rfl⟩

/-- Even every response to every plan and prior act together can fail to
identify a single ward's representative. The full profiles number 2^n. -/
theorem council_without_named_delegate (c : Clock) (q : ℕ) (weight : Fin n → Bool → ℕ)
    (clear : q ≤ floorScore weight) :
    Nat.card (Fin n → Bool) = 2 ^ n ∧
    ∀ i : Fin n, ¬ ∃ read : CCF Plan Bool Bool → Bool,
      ∀ x, read (responses c q (total weight x)) = x i := by
  constructor
  · simp
  · intro i
    have same (x : Fin n → Bool) : responses c q (total weight x) = responses c q q := by
      simp [responses, clear.trans (floor_le weight x)]
    exact no_functional_of_fiber_separation
      (obs := fun x => responses c q (total weight x)) (target := fun x => x i)
      ((same (fun _ => false)).trans (same (fun _ => true)).symm) (by decide)

/-- If the two wards must choose the same side, the separate minima of zero
cannot coexist. Both legal profiles reach a quorum of one. -/
theorem correlated_choices :
    let w : Fin 2 → Bool → ℕ := fun i b => if (i = 0) = (b = true) then 1 else 0
    floorScore w = 0 ∧ ∀ b, total w (fun _ => b) = 1 := by
  intro w
  constructor
  · decide
  · intro b
    cases b <;> decide

/-- A stronger acquaintance proposal demands an enacted token of each complete
profile, now indexed as a circumstance. Every occasion has a single decree.
The bound counts occasions, with no inference about the identity of a bearer. -/
theorem cost_of_enacted_examples {S : Type*} [Finite S]
    (t : CCF (Fin n → Bool) Bool Bool) (issue : S → Option (Fin n → Bool))
    (covers : ∀ x, ∃ s, Enacts t (issue s) (some (x, t.trace x))) :
    2 ^ n ≤ Nat.card S ∧
    ∃ menu : (Fin n → Bool) → Option (Fin n → Bool),
      ∀ x, Enacts t (menu x) (some (x, t.trace x)) := by
  choose slot hs using covers
  have project (x : Fin n → Bool) : issue (slot x) = some x := by
    have e := congrArg (Option.map Prod.fst) ((enacts_iff_actualize ..).mp (hs x))
    cases h : issue (slot x) <;> simp [actualize, h] at e ⊢
    exact e
  have inj : Function.Injective slot := by
    intro x y h
    exact Option.some.inj ((project x).symm.trans ((congrArg issue h).trans (project y)))
  refine ⟨?_, some, fun x => (enacts_iff_actualize ..).mpr rfl⟩
  simpa using Nat.card_le_card_of_injective slot inj

/-! ## How much can the outcomes themselves reveal?

A diary is newest first. Entries record a setting and the truth value of an
event. The investigator can condition the next setting on the whole diary.
R a b means a positive response at a transfers to b. Only reflexivity and
transitivity are assumed. The response law need not be known to the observer.
-/

section Evidence

variable {A : Type*}

abbrev Policy (A : Type*) := List (A × Prop) → A

def diary (choose : Policy A) (f : A → Prop) : ℕ → List (A × Prop)
  | 0 => []
  | n + 1 =>
    let past := diary choose f n
    (choose past, f (choose past)) :: past

def probe (choose : Policy A) (f : A → Prop) (n : ℕ) : A := choose (diary choose f n)

theorem same_diary_iff (choose : Policy A) (f g : A → Prop) :
    (∀ n, diary choose f n = diary choose g n) ↔
    ∀ n, f (probe choose f n) ↔ g (probe choose f n) := by
  constructor
  · intro h n
    have e := h (n + 1)
    rw [diary, diary, ← h n] at e
    exact Iff.of_eq (congrArg Prod.snd (List.cons.inj e).1)
  · intro h n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [diary, diary, ← ih]
      exact congrArg (fun p => (probe choose f n, p) :: diary choose f n) (propext (h n))

/-- With a known clock and quorum, only support varies. The itinerary also
determines Saul's first act, so including that act adds no information. -/
def delivered (c : Clock) (q v : ℕ) (p : Plan) : Prop := surrender c q v p = true

/-- Without any trial at which David is still present, *every* support count
fits the diary, even after recalculating the investigator's later choices. -/
theorem learns_keilah_iff_exposed (c : Clock) (q v : ℕ) (choose : Policy Plan)
    (ready : c.launch ≤ c.lastLaunch) (positive : 0 < q) :
    (∀ k, (∀ n, diary choose (delivered c q v) n = diary choose (delivered c q k) n) →
      (delivered c q v .stay ↔ delivered c q k .stay)) ↔
    ∃ n, present c (probe choose (delivered c q v) n) = true := by
  constructor
  · intro learn
    by_contra never
    have indist (k : ℕ) : ∀ n,
        diary choose (delivered c q v) n = diary choose (delivered c q k) n := by
      apply (same_diary_iff ..).mpr
      intro m
      have absent : present c (probe choose (delivered c q v) m) ≠ true :=
        fun h => never ⟨m, h⟩
      simp [delivered, surrender_iff, absent]
    have clash := (learn 0 (indist 0)).symm.trans (learn q (indist q))
    simp [delivered, surrender_iff, ready, present, Nat.not_le.mpr positive] at clash
  · rintro ⟨m, there⟩ k same
    have agree := (same_diary_iff ..).mp same m
    have onSite : present c .stay = true := rfl
    simpa only [delivered, surrender_iff, there, onSite] using agree

def Stable (R : A → A → Prop) (f : A → Prop) : Prop :=
  ∀ ⦃a b⦄, R a b → f a → f b

def Identifies (R : A → A → Prop) (choose : Policy A) (f : A → Prop) (q : A) : Prop :=
  ∀ g, Stable R g → (∀ n, diary choose f n = diary choose g n) → (f q ↔ g q)

/-- Sharp identification from the entire adaptive record. A positive transfers
forward, a negative backward. In the gap, two explicit monotone extensions fit
every interview, including all later questions selected from earlier answers. -/
theorem adaptive_identification_iff (R : A → A → Prop)
    (refl : ∀ a, R a a) (step : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (choose : Policy A) (f : A → Prop) (hf : Stable R f) (q : A) :
    Identifies R choose f q ↔
    (∃ n, R (probe choose f n) q ∧ f (probe choose f n)) ∨
    (∃ n, R q (probe choose f n) ∧ ¬ f (probe choose f n)) := by
  let a := probe choose f
  constructor
  · intro identify
    by_cases hit : f q
    · let lower := fun z => ∃ n, R (a n) z ∧ f (a n)
      have mono : Stable R lower := by
        rintro x y hxy ⟨n, hx, hn⟩
        exact ⟨n, step hx hxy, hn⟩
      have same : ∀ n, f (a n) ↔ lower (a n) := by
        intro n
        exact ⟨fun h => ⟨n, refl _, h⟩, fun ⟨_, hr, h⟩ => hf hr h⟩
      exact Or.inl ((identify lower mono ((same_diary_iff ..).mpr same)).mp hit)
    · let upper := fun z => ∀ n, R z (a n) → f (a n)
      have mono : Stable R upper := fun _ _ hxy hx n hy => hx n (step hxy hy)
      have same : ∀ n, f (a n) ↔ upper (a n) :=
        fun n => ⟨fun h _ hr => hf hr h, fun h => h n (refl _)⟩
      right
      by_contra none
      apply hit
      apply (identify upper mono ((same_diary_iff ..).mpr same)).mpr
      intro n hr
      by_contra hn
      exact none ⟨n, hr, hn⟩
  · intro witness g hg eq
    have same := (same_diary_iff ..).mp eq
    rcases witness with ⟨n, hr, hn⟩ | ⟨n, hr, hn⟩
    · exact ⟨fun _ => hg hr ((same n).mp hn), fun _ => hf hr hn⟩
    · exact ⟨fun h => (hn (hf hr h)).elim, fun h => (hn ((same n).mpr (hg hr h))).elim⟩

/-- No policy whose every recorded outcome is safe can learn a true positive
from those outcomes alone. This remains so for an infinite series of probes. -/
theorem successful_prevention_hides_positive (R : A → A → Prop)
    (refl : ∀ a, R a a) (step : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (choose : Policy A) (f : A → Prop) (hf : Stable R f) (q : A) (positive : f q)
    (safe : ∀ n, ¬ f (probe choose f n)) : ¬ Identifies R choose f q := by
  intro h
  rcases (adaptive_identification_iff R refl step choose f hf q).mp h with
    ⟨n, _, hn⟩ | ⟨_, hr, hn⟩
  · exact safe n hn
  · exact hn (hf hr positive)

/-- Even granting a favorable monotonicity assumption for comparable signs,
seeing other cities at any exposure and this city only at lesser, negative
exposures cannot identify what this city would have done at the proposed level. -/
def withinCity {C : Type*} (a b : C × ℕ) : Prop := a.1 = b.1 ∧ a.2 ≤ b.2

theorem other_cities_do_not_settle {C : Type*} (choose : Policy (C × ℕ))
    (f : C × ℕ → Prop) (hf : Stable withinCity f) (city : C) (level : ℕ)
    (limited : ∀ n, (probe choose f n).1 = city →
      (probe choose f n).2 < level ∧ ¬ f (probe choose f n)) :
    ¬ Identifies withinCity choose f (city, level) := by
  intro h
  have test := adaptive_identification_iff withinCity (fun _ => ⟨rfl, le_rfl⟩)
    (fun _ _ _ h k => ⟨h.1.trans k.1, h.2.trans k.2⟩) choose f hf (city, level)
  rcases test.mp h with ⟨n, hr, hn⟩ | ⟨n, hr, _⟩
  · exact (limited n hr.1).2 hn
  · exact (Nat.not_le_of_lt (limited n hr.1.symm).1) hr.2

end Evidence

/- Audit all theorems introduced by this file, including helper proofs. -/
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in (← Lean.getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      checked := checked + 1
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on {dep}"
  if checked == 0 then throwError "No local theorems were checked"
  Lean.logInfo m!"Checked logical dependencies of {checked} theorems."

end DDF.Explorations.Q07
