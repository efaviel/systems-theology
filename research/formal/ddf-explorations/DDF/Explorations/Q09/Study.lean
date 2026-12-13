import DDF.Theology.PrayerPetitionAndProvidentialInteraction
import DDF.Interop.CausalDoCalculusAndIdentifiability
import DDF.Foundations.ResponsePlansAndClockFamilies

/-!
# Q09. The king who could answer a death sentence

In 2 Kings 20:1-11, did Hezekiah's prayer change the history of the universe?
Can one person help determine which permissible history is realized? Do the
death announcement, the prayer, fifteen added years and a shadow going back
ten steps distinguish a changed continuation, a conditional plan, and a past
rewritten while its records survive?

**My reading.** Yes, in the sense of participating in what happens next.
Isaiah is sent back almost before he has left. The answer singles out the
prayer and the tears. Hezekiah asks to be remembered. He neither specifies
fifteen years nor buys them. The account also gives the figs a place in the
healing and names David and God's own sake in the defense of the city. One
cannot credit every consequence to this prayer alone. A different span of
one embodied life would already distinguish two complete histories. It need
not alter every other event, or erase a death previously experienced.

I take the first speech as an actionable warning. There is no explicit
condition in v. 1. Jeremiah 18:7-10 supplies an analogy for responsive
announcements about nations. Its scope leaves this illness open. The
surprise in `warning_feedback` is that a completely accurate *public forecast*
of the outcome it helps produce can be impossible. If a death announcement
elicits precisely the petition that averts death, announcing death makes the
forecast false and announcing recovery removes the occasion for the prayer.
An accurate prognosis under silence can then save the hearer. The paradox
concerns a particular public message. In `known_alternatives` one agent
already knows each reply on its own complete course. Holding the entire
content of that knowledge fixed *across* the two courses would force them
to be the same course. Only the character, policy and created prefix are
held fixed. The distinction matters even before the petition is uttered.

**Rule 2.** The association between crisis and prayer here is hypothetical.
The king's act is modeled as a free
invitation. A frightened utterance alone does not establish that premise.
Reply selection compares the DDF values of granting and withholding. If the
benefit lies strictly between the two relational thresholds, a fixed policy
and a fixed prehistory permit a change under intervention on the petition.
The same policy can be specified before either choice. Calling its evaluation
a new decision or a branch of an eternal plan adds no observable distinction.
The model assumes both interventions are meaningful for this comparison.
It cannot establish libertarian freedom or determine what God would have done.

The account gives an addition to life. Reading it as a fifteen-year contrast
between granting and withholding is an extra bridge. Even granting that
bridge, `sharp_years` exhibits every mean effect from zero to fifteen in a
family with the *same entire observable law*. Prior authorization can make a
gift shared even in silence. An individual in this model receives one of the
two endpoints. A separate bodily rescue can mask a change of reply as well.
The mathematical gap is specific. Under the independent response noise in
the DDF causal model, observing both actions in comparable crisis cases
would identify their mean contrast. One sign in one case cannot fill
that missing cell. The model weights and utility scale are illustrative.
There is no inference that unanswered prayer reflects deficient faith.

**The second request.** In vv. 8-11 Hezekiah asks for confirmation of healing
and the third-day ascent. He specifies the hard direction and Isaiah calls
out. The narrative gives this sign the role of confirming a promise already made.
Even a perfect answer to every such challenge need not expose the unasked
branch of the earlier prayer. Only reports generated from the observed
course and the same challenge are covered. A sign independently disclosing
the silent counterfactual would be additional evidence.

The NET note on v. 9 flags an emendation behind the two-way offer. The
fresh-choice experiment below is conditional on that stronger reading. The
ten-step retreat itself is common ground. Isaiah 38:8 even speaks of the sun
returning on the steps. Neither passage gives an independent clock comparison.
The observed displacement constrains one reading. A record of the challenge
that survives return to an earlier reading is itself evidence against an
exact reset of *all* carriers with no new input if the record reliably
tracks fresh alternatives. For two directions the exact cost of reliable
recall is at least two distinguishable surviving states, one bit. A single
correct report cannot establish this reliability. A partial rewrite can
hide in distinctions lost by the archive. To improve the test, seek independent
clock readings, a preserved pre-sign record with known custody, or grounds
for excluding an unasked grant or an independent route to recovery.

Texts consulted, including the translation notes on 2 Kings 20:4, 9 and 11

* https://www.biblegateway.com/passage/?search=2Kings+20%3A1-11&version=NLT%3BNET%3BNIV
* https://ebible.org/eng-web/ISA38.htm
* https://ebible.org/eng-web/JER18.htm
-/

namespace DDF.Explorations.Q09

open DDF.Theology.PrayerPetitionAndProvidentialInteraction
open DDF.Interop.CausalDoCalculusAndIdentifiability
open DDF.Foundations.ResponsePlansAndClockFamilies

/-! ## What could a truthful warning say?

The public announcement is a Boolean, true for death. The response to a
message and survival given that response are independent functions. No
assumption about either is needed for the first equivalence.
-/

theorem warning_feedback (asks survives : Bool → Bool) :
    (¬ ∃ death : Bool, death = !(survives (asks death))) ↔
      survives (asks false) = false ∧ survives (asks true) = true := by
  cases hf : survives (asks false) <;> cases ht : survives (asks true) <;>
    simp [Bool.exists_bool, hf, ht]

/-- Announce the prognosis under silence, then let the hearer respond.
The announcement can be true in this sense and help avert its own content. -/
theorem actionable_warning (survives : Bool → Bool)
    (fatal : survives false = false) (rescued : survives true = true) :
    let death := !(survives false)
    death = true ∧ survives death = true ∧
      ¬ ∃ w : Bool, w = !(survives (id w)) := by
  exact ⟨by simp [fatal], by simp [fatal, rescued], (warning_feedback _ _).mpr ⟨fatal, rescued⟩⟩

/-- Keep the agent, character, policy, prior human events and other petition
dates fixed. DDF's complete-course semantics does not identify omniscient
knowledge at any time on one course with knowledge on the alternate course. -/
theorem known_alternatives {agent : Agent Course} (hk : agent.Omniscient)
    (hg : agent.Good) (hv : agent.character.InRange) (c : Course) (n : ℕ) :
    let free := Function.update c n Petition.free
    let quiet := Function.update c n Petition.silent
    let plan := fun w : Course => fun k => agent.respond (w k)
    prefixHistory free (plan free) n = prefixHistory quiet (plan quiet) n ∧
    plan free n = .grant ∧ plan quiet n = .withhold ∧
    (∀ t, agent.knows t free {w | plan w n = .grant}) ∧
    (∀ t, agent.knows t quiet {w | plan w n = .withhold}) ∧
    ∀ s t, agent.knows s free ≠ agent.knows t quiet := by
  dsimp only
  have opt (w : Course) : IsPlan agent.character w (fun k => agent.respond (w k)) :=
    fun k => hg (w k)
  obtain ⟨same, yes, no⟩ := (same_date_counterfactual hv c n).2 _ _ (opt _) (opt _)
  refine ⟨same, yes, no, fun t => (hk t _ _).mpr yes, fun t => (hk t _ _).mpr no, ?_⟩
  intro s t eq
  have sameCourse := (Agent.knowledge_eq_iff hk s t _ _).mp eq
  have clash := congrFun sameCourse n
  simp at clash

/-! ## Structural intervention with a DDF reply mechanism -/

/-- Choose the higher-valued reply. The arbitrary tie convention is never
used to infer responsiveness, since the DDF strict interval excludes ties. -/
def choose (v : Valuation) (a : Bool) (p : Petition) : Reply :=
  if v.goodValue (outcomeWithAuthorization a p .withhold) <
     v.goodValue (outcomeWithAuthorization a p .grant) then .grant else .withhold

theorem choose_optimal (v : Valuation) (a : Bool) (p : Petition) :
    v.OptimalWithAuthorization a p (choose v a p) := by
  intro other
  unfold choose
  split
  · next h => cases other <;> first | exact le_rfl | exact h.le
  · next h => cases other <;> first | exact le_rfl | exact le_of_not_gt h

def grant (v : Valuation) (a x : Bool) : Bool :=
  decide (choose v a (if x then .free else .silent) = .grant)

theorem grant_rule {v : Valuation} (hv : v.InRange) (a x : Bool) :
    grant v a x = (a || x) := by
  unfold grant
  rw [(optimal_with_authorization_iff hv a _ _).mp (choose_optimal v a _)]
  cases a <;> cases x <;> rfl

noncomputable section

abbrev Rate := Set.Icc (0 : ℝ) 1

/-- Baseline z describes a crisis covered by a possible standing invitation.
In this deliberately difficult sample exactly those in crisis pray. The
independent latent bit e says whether the invitation is already in force.
It stays fixed in the two surgical runs. The invitation applies only in a
crisis. The baseline describes circumstances prior to the speech act. -/
def model (v : Valuation) (μ : FiniteLaw Bool) (a : Rate) : OrderedModel Bool Bool Bool where
  upstream := μ
  residual := DDF.Interop.CausalDoCalculusAndIdentifiability.Examples.coin a.val a.property
  baseline := id
  assign z _ := z
  response := .both (fun z x e => grant v (z && e) x)

variable {v : Valuation} (hv : v.InRange) (μ : FiniteLaw Bool) (a : Rate)

include hv

/-- Surgery on the petition leaves the pre-petition context in place. -/
theorem operated (z e x : Bool) :
    ((model v μ a).scm.doAt .second x).run (z, e) =
      OrderedModel.values z x ((z && e) || x) := by
  rw [OrderedModel.do_second_run]
  change OrderedModel.values z x (grant v (z && e) x) = _
  rw [grant_rule hv]

def replyUnder (v : Valuation) (μ : FiniteLaw Bool) (a : Rate) (e x : Bool) : Bool :=
  ((model v μ a).scm.doAt .second x).run (true, e) .outcome

/-- A person's body need not distinguish all replies. A physical contrast
at any observable coordinate suffices for different whole continuations. -/
theorem pivotal_iff {HistoryType : Type*} (course : Bool → HistoryType) (e : Bool) :
    course (replyUnder v μ a e true) ≠ course (replyUnder v μ a e false) ↔
      e = false ∧ course true ≠ course false := by
  cases e <;> simp [replyUnder, operated hv, OrderedModel.values]

/-- If an alternative treatment suffices, even a different reply can give
the same lifespan. The text does not decide the effect of the figs alone. -/
theorem backup_rescue (years : ℕ) (backup : Bool) :
    let span := fun g : Bool => if g || backup then years + 15 else years
    replyUnder v μ a false true ≠ replyUnder v μ a false false ∧
      (span (replyUnder v μ a false true) = span (replyUnder v μ a false false) ↔
        backup = true) := by
  cases backup <;> simp [replyUnder, operated hv, OrderedModel.values]

/-- Apply the warning test to a concrete do-intervention. Here granting is
assumed to be exactly what averts death in this crisis. -/
theorem forecast_obstruction (asks : Bool → Bool) (e : Bool) :
    (¬ ∃ w : Bool, w = !(replyUnder v μ a e (asks w))) ↔
      e = false ∧ asks false = false ∧ asks true = true := by
  rw [warning_feedback]
  cases e <;> simp [replyUnder, operated hv, OrderedModel.values]

/-- Even an arbitrary downstream report can be tested as an event of the
complete visible trajectory. This includes a distinct test for each sign
request. The latent authorization itself is outside that trajectory. -/
theorem all_visible_events (test : (Site → Bool) → Prop) :
    (model v μ a).scm.event test =
      μ.prob (fun z => test (OrderedModel.values z z z)) := by
  unfold SCM.event
  rw [← μ.first_marginal (model v μ a).residual (fun z => test (OrderedModel.values z z z))]
  apply FiniteLaw.prob_congr
  rintro ⟨z, e⟩
  rw [OrderedModel.observational_run]
  change test (OrderedModel.values z z (grant v (z && e) z)) ↔ test (OrderedModel.values z z z)
  rw [grant_rule hv]
  cases z <;> cases e <;> rfl

omit hv in
theorem no_silent_comparison (hμ : μ.prob (fun z => z = true) ≠ 0) :
    ¬ (model v μ a).Overlap false := by
  intro overlap
  have present : (model v μ a).prior true ≠ 0 := by
    rw [OrderedModel.prior_mass]
    exact hμ
  have missing := overlap true present
  simp [OrderedModel.cell_mass, model, FiniteLaw.prob] at missing

/-- These are conditional *interventional* probabilities within the crisis
stratum. The observational silent cell in that stratum is empty. -/
theorem crisis_risks (hμ : μ.prob (fun z => z = true) ≠ 0) :
    (model v μ a).doConditional true true true = 1 ∧
      (model v μ a).doConditional true false true = a.val := by
  have present : (model v μ a).prior true ≠ 0 := by
    rw [OrderedModel.prior_mass]
    exact hμ
  rw [OrderedModel.doConditional_eq_kernel _ _ _ present,
    OrderedModel.doConditional_eq_kernel _ _ _ present]
  simp [OrderedModel.kernel, model, Response.apply, grant_rule hv, FiniteLaw.prob,
    DDF.Interop.CausalDoCalculusAndIdentifiability.Examples.coin]

/-- The body is represented by its two potential lifespans. This assumes
the petition affects lifespan only through the reply. No numerical duration
or ordering of these spans is imposed in the expectation. -/
def meanSpan (span : Bool → ℝ) (p : ℝ) : ℝ :=
  p * span true + (1 - p) * span false

def yearsEffect (M : OrderedModel Bool Bool Bool) (span : Bool → ℝ) : ℝ :=
  meanSpan span (M.doConditional true true true) - meanSpan span (M.doConditional true false true)

omit hv in
theorem years_decomposition (M : OrderedModel Bool Bool Bool) (span : Bool → ℝ) :
    yearsEffect M span =
      (span true - span false) * (M.doConditional true true true - M.doConditional true false true) := by
  unfold yearsEffect meanSpan
  ring

omit hv in
/-- What the rival models lack. Within DDF's independent-noise model,
positive support for both actions in this one stratum suffices. -/
theorem recover_with_comparisons (M : OrderedModel Bool Bool Bool) (span : Bool → ℝ)
    (present : M.prior true ≠ 0) (both : ∀ x, M.cell true x ≠ 0) :
    yearsEffect M span =
      meanSpan span (M.conditional true true true) - meanSpan span (M.conditional true false true) := by
  rw [yearsEffect, M.doConditional_eq_kernel _ _ present, M.doConditional_eq_kernel _ _ present,
    M.conditional_eq_kernel _ (both true), M.conditional_eq_kernel _ (both false)]

/-- All and only the indicated mean effects occur while the *entire*
observable event law stays fixed. Both endpoints are attained. -/
theorem sharp_years (hμ : μ.prob (fun z => z = true) ≠ 0)
    (span : Bool → ℝ) (bridge : span true = span false + 15) (y : ℝ) :
    (∃ b : Rate, (∀ test, (model v μ b).scm.event test = (model v μ a).scm.event test) ∧
      yearsEffect (model v μ b) span = y) ↔ y ∈ Set.Icc (0 : ℝ) 15 := by
  have gap : span true - span false = 15 := by linarith
  constructor
  · rintro ⟨b, _, rfl⟩
    obtain ⟨t, f⟩ := crisis_risks hv μ b hμ
    rw [years_decomposition, gap, t, f]
    constructor <;> linarith [b.property.1, b.property.2]
  · rintro ⟨lo, hi⟩
    let b : Rate := ⟨1 - y / 15, by constructor <;> linarith⟩
    refine ⟨b, fun test => (all_visible_events hv μ b test).trans
      (all_visible_events hv μ a test).symm, ?_⟩
    obtain ⟨t, f⟩ := crisis_risks hv μ b hμ
    rw [years_decomposition, gap, t, f]
    change 15 * (1 - (1 - y / 15)) = y
    ring

omit hv in
/-- Joint consistency of the character and knowledge assumptions, with
both crisis and ordinary cases represented in a concrete population. -/
theorem live_inputs :
    ∃ (agent : Agent Course) (law : FiniteLaw Bool), agent.Omniscient ∧
      agent.Good ∧ agent.character.InRange ∧ ∀ z, law.prob (fun w => w = z) ≠ 0 := by
  let character : Valuation := ⟨2, 5, 1⟩
  have inside : character.InRange := by
    change -(1 : ℤ) < 2 ∧ (2 : ℤ) < 5
    decide
  obtain ⟨good, knew, _⟩ := Agent.partner_good_omniscient (W := Course) character inside
    (fun _ => .silent)
  refine ⟨Agent.partner Course character,
    DDF.Interop.CausalDoCalculusAndIdentifiability.Examples.coin (1 / 2)
      (by constructor <;> norm_num), knew, good, inside, ?_⟩
  intro z
  cases z <;> norm_num [FiniteLaw.prob, DDF.Interop.CausalDoCalculusAndIdentifiability.Examples.coin]

end

/-! ## What went backward?

Write a local reading as regular advance plus an offset in step units.
The offset absorbs every unknown change of geometry or mechanism. This
kinematic identity does not specify a cause or convert steps into hours.
-/

theorem displacement (advance change : ℤ) (h : 0 ≤ advance) :
    advance + change = -10 ↔ change = -(10 + advance) ∧ change ≤ -10 := by
  omega

/-- Every forward advance is compatible with the observed displacement
in this class, including advance zero. -/
theorem positive_time_compatible (t : ℕ) :
    ∃ change : ℤ, (t : ℤ) + change = -10 :=
  ⟨-(10 + (t : ℤ)), by omega⟩

/-- A plan only reads the past of each stipulated clock. If a change at
request q can affect the later sign s, a shadow coordinate that decreases
between those observations cannot also serve as a strict causal clock.
Conversely, common order suffices to construct such a local channel. -/
theorem shadow_clock_test {Event Index : Type*} (C : ClockFamily Event Index)
    (q s : Event) (shadow : Event → ℤ) (retreat : shadow s = shadow q - 10) :
    (∃ P : ResponsePlan Event, (∀ i, DependsOn P (C.earlier i)) ∧ Influences P q s ∧
      ¬ DependsOn P (fun x y => shadow x < shadow y)) ↔ C.commonPast q s := by
  constructor
  · rintro ⟨_, locality, hit, _⟩
    exact C.influence_edge locality hit
  · intro earlier
    let rel := fun x y : Event => x = q ∧ y = s
    have hit := (petitionRule_influences rel q s).mpr ⟨rfl, rfl⟩
    refine ⟨petitionRule rel, (C.petition_iff rel).mpr ?_, hit, ?_⟩
    · rintro x y ⟨rfl, rfl⟩
      exact earlier
    · intro localShadow
      let dial : ClockFamily Event Unit := ⟨fun _ x y => shadow x < shadow y⟩
      have lt : shadow q < shadow s := dial.influence_edge (fun _ => localShadow) hit ()
      omega

/-! ## A restored reading, a restored world, and a surviving witness

The core is reset to one common pre-challenge state. Anything that can still
vary with the choice, including a later input from outside, belongs in M.
The bound counts distinct challenges answered correctly by one deterministic
protocol. There is no assumption that this king was randomized or that the
episode can be repeated.
-/

section Records

variable {K M C Record View Report : Type*}

/-- Separate what happened, the mark it left, the part a witness can
inspect and the testimony subsequently delivered. -/
def testimony (mark : K → Record) (inspect : Record → View) (tell : View → Report) :
    K → Report := tell ∘ inspect ∘ mark

/-- No procedure comparing two reports can invariably detect a changed
past unless the entire evidence channel separates admissible pasts.
Even this criterion presupposes a trusted report from before the change. -/
theorem rewrite_detection_iff (mark : K → Record) (inspect : Record → View)
    (tell : View → Report) :
    let read := testimony mark inspect tell
    (∃ detects : Report → Report → Prop, ∀ x y, detects (read x) (read y) ↔ x ≠ y) ↔
      Function.Injective read := by
  dsimp only
  constructor
  · rintro ⟨detects, correct⟩ x y eq
    by_contra ne
    have yes := (correct x y).mpr ne
    rw [eq] at yes
    exact (correct y y).mp yes rfl
  · intro inj
    exact ⟨(· ≠ ·), fun x y => not_congr inj.eq_iff⟩

/-- Change one unarchived fact. Even an ideal observer of every surviving
mark and any subsequent reanalysis receive the same data in these worlds. -/
theorem hidden_rewrite (old : K) (store : K → Record) (inspect : Record → View)
    (tell : View → Report) :
    let read := testimony (fun w : K × Bool => store w.1) inspect tell
    (old, false) ≠ (old, true) ∧ read (old, false) = read (old, true) :=
  ⟨by simp, rfl⟩

/-- If only m residual states survive, at most m fresh choices can be
correctly reported. For a complete reset M is a singleton. -/
theorem reset_capacity [Fintype C] [DecidableEq C] [Fintype M]
    (old : K) (after : C → K × M) (restore : ∀ d, (after d).1 = old)
    (mark : K × M → Record) (inspect : Record → View) (tell : View → C) :
    Fintype.card {d : C // testimony mark inspect tell (after d) = d} ≤ Fintype.card M := by
  refine Fintype.card_le_of_injective (fun d => (after d.val).2) ?_
  intro x y eq
  apply Subtype.ext
  have same : after x.val = after y.val :=
    Prod.ext ((restore _).trans (restore _).symm) eq
  exact x.property.symm.trans ((congrArg (testimony mark inspect tell) same).trans y.property)

/-- With unrestricted recording and decoding, the information bound is
also sufficient. An extra carrier of exactly one bit suffices for the two
directions even if the entire rest of the world is restored. -/
theorem perfect_recall_iff [Fintype C] [Nonempty C] [Fintype M] (old : K) :
    (∃ after : C → K × M, (∀ d, (after d).1 = old) ∧
      ∃ read : K × M → C, ∀ d, read (after d) = d) ↔
      Fintype.card C ≤ Fintype.card M := by
  constructor
  · rintro ⟨after, restore, read, ok⟩
    refine Fintype.card_le_of_injective (fun d => (after d).2) ?_
    intro x y eq
    have same : after x = after y := Prod.ext ((restore _).trans (restore _).symm) eq
    exact (ok x).symm.trans ((congrArg read same).trans (ok y))
  · intro enough
    obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le enough
    exact ⟨fun d => (old, code d), fun _ => rfl, fun w => Function.invFun code w.2,
      Function.leftInverse_invFun code.injective⟩

end Records

#print axioms known_alternatives
#print axioms pivotal_iff
#print axioms forecast_obstruction
#print axioms live_inputs
#print axioms recover_with_comparisons
#print axioms sharp_years
#print axioms shadow_clock_test
#print axioms rewrite_detection_iff
#print axioms reset_capacity
#print axioms perfect_recall_iff

end DDF.Explorations.Q09
