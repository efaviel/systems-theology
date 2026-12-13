import DDF.Reality.DisputeResolutionEngine
import DDF.Rivals.ConditionalImmortalitySteelman
import DDF.Rivals.UniversalReconciliationSteelman
import DDF.Reality.JusticeRedressAndFinality
import DDF.Foundations.ProbabilityAndBayesianInference

/-!
# Hinge 4: Free Refusal vs. Restorative Grace (Finality Dynamics)

## What is this Hinge arguing over?
Assume the shared moral core holds (`SharedCore`): God extends standing,
truthful, non-coercive invitations in lasting clarity, delivers truthful
verdicts and living redress to every injured victim, and never inflicts
unending pointless torment. Hinge 4 asks what happens to free creatures in the
long run across three competing accounts of finality:
1. **Restorative universalism (`UniversalReconciliation`):** every creature
   eventually assents freely and enters lasting communion.
2. **Conditional immortality / free self-sealing (`ConditionalCessation`):**
   some creatures exercise a competent, informed, uncoerced final refusal and
   permanently cease to exist.
3. **Endless deliberation (`EndlessDeliberation`):** some creatures keep
   declining or requesting more time forever, neither assenting nor sealing.
   A further complication is *gradual character hardening* (`HardensAfter`),
   where repeated declines close off future assent even without any seal.

## Why does Lean leave Hinge 4 open instead of faking a proof?
This module proves that the shared core leaves all three ultimate outcomes
open (`restorative_model`, `divided_model`, `oscillating_countermodel`) and
establishes two sharp impossibility barriers showing why no finite mortal
record can settle Hinge 4:
- **Deterministic barrier (`no_finite_record_decides_fate`):** given the entire
  invitation stream and every creaturely reply through any finite horizon `d`,
  distinct continuations lead to communion, cessation, or endless deliberation.
- **Probabilistic barrier (`same_prefix_opposite_tail_twins`):** after *any*
  finite horizon `M` with any positive stay probabilities `p`, two hazard
  schedules agree identically on every step `t < M` and every cumulative open
  probability through `M`, yet one drives endless deliberation to probability
  `0` while the other preserves positive probability `(∏ t < M, p t) / 2 > 0`.
- **Equal-footing single-disclosure barrier (`single_disclosure_universal_requires_extra_premise`):**
  switching from repeated invitations to a single adequate disclosure with
  healed capacity does not resolve the hinge either; universal reception still
  requires setting unobservable refusal (and unresolved) probabilities to `0`.

## Inputs and outputs
**Inputs fed into this Hinge:**
- `Invitation` terms (`offered`, `disclosed`, `understood`, `permitsSeal`) and
  creature `Reply` streams (`assent`, `decline`, `deliberate`, `seal`), forming
  `Life` and `World`.
- `SealAssessment` findings (`coerced`, `competentForIrreversibleCessation`,
  `understandsIrreversibility`) and the seal policy `HonorsOnlyVoluntarySeals`,
  contrasting a *voluntary-only seal policy* against *unrestricted seals*.
- Continuation availability `available : Life → Prop`, including gradual
  hardening `HardensAfter limit`.
- Repeated-invitation conditional stay chances `stayChance μ life t` (and
  settlement hazards `1 - stayChance μ life t`) on a probability space `(Ω, μ)`.
- Neutral single-disclosure models (`SingleDisclosureTwoOutcomeModel`,
  `SingleDisclosureThreeOutcomeModel`) evaluated on equal footing with repeated
  invitations.

**Main outputs and proved theorems:**
- **Exact trilemma (`exact_trilemma`, `both_exact_hinges`):** every life ends
  in exactly one of `communion`, `cessation`, or `deliberation`; universal
  reconciliation holds iff neither permanent self-sealing nor endless
  deliberation occurs (`universal_reconciliation_iff`).
- **Voluntary-only vs. unrestricted seals (`core_admits_involuntary_cessation`,
  `cessation_iff_voluntary_seal`, `voluntary_seal_exact_hinge`):** without the
  explicit `HonorsOnlyVoluntarySeals` policy, the shared core admits coerced,
  incompetent, uninformed cessation; adding the policy restricts cessation
  strictly to voluntary seals.
- **Hardening breaks the seal equivalence (`hardening_binds_exactly_at_threshold`,
  `hardening_breaks_binding_iff_seal`):** once repeated declines harden the
  will, refusal becomes permanently binding at the threshold even with no seal
  on offer.
- **Exact summability classification (`endless_deliberation_pos_iff_summable_hazard`):**
  endless deliberation retains positive probability iff the settlement hazard
  series `∑ t, (1 - stayChance μ life t)` converges, illustrated by exact
  closed-form harmonic vs. square-summable benchmarks (`harmonic_hazard_prod_exact`,
  `square_summable_hazard_prod_exact`) and the finite-horizon impossibility
  theorem (`same_prefix_opposite_tail_twins`).
- **Neutral single-disclosure parity (`single_disclosure_universal_requires_extra_premise`):**
  both two-outcome and three-outcome single-disclosure models remain open
  without an extra zero-refusal premise.
-/

namespace DDF.Hinges.FreeRefusalVsRestorativeGraceHinge

open DDF.Reality.JusticeRedressAndFinality (PersonalState)
open DDF.Rivals.UniversalReconciliationSteelman (End)
open DDF.Rivals.ConditionalImmortalitySteelman (Facts Docket EventuallyAlways)
open DDF.Reality.DisputeResolutionEngine (ExactHinge exactHinge_iff)

/-- The four possible responses a creature can give at an encounter occasion:
- `assent`: freely accept the invitation into lasting communion.
- `decline`: provisionally refuse at this occasion while remaining open.
- `deliberate`: request more time to deliberate while remaining open.
- `seal`: request permanent final refusal (cessation), effective only if clear
  and authorized by `permitsSeal`. -/
inductive Reply
  | assent | decline | deliberate | seal
  deriving DecidableEq

/-- The terms and intelligibility of an encounter at one occasion.
Permission to seal (`permitsSeal`) is an explicit independent flag, separate
from whether the invitation is offered and clearly understood. -/
structure Invitation where
  /-- Whether an encounter invitation is extended at this occasion. -/
  offered : Bool
  /-- What end is actually disclosed by the invitation (`.good` when truthful). -/
  disclosed : End
  /-- What end the creature actually understands at this occasion. -/
  understood : End
  /-- Whether the invitation authorizes a lucid `.seal` reply to end life. -/
  permitsSeal : Bool

/-- Clear, lucid encounter: the invitation is offered, genuinely discloses
`.good`, and is accurately understood as `.good`. -/
def Invitation.Clear (i : Invitation) : Prop :=
  i.offered = true ∧ i.disclosed = .good ∧ i.understood = i.disclosed

instance (i : Invitation) : Decidable i.Clear :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A creature's complete timeline of encounter invitations and counterfactual
replies. The `answer` stream says what the creature would reply if still open
(`.excluded`); once settled in `.communion` or `.ceased`, no further reply is
actually given (`Life.reply`). -/
structure Life where
  /-- Encounter terms at each discrete occasion `t : ℕ`. -/
  invitation : ℕ → Invitation
  /-- Creature's reply stream at each occasion `t : ℕ`. -/
  answer : ℕ → Reply

/-- Single-step state transition law: `.communion` and `.ceased` are absorbing
terminal states; an `.excluded` (open) life enters `.communion` on clear
`.assent`, enters `.ceased` on clear `.seal` when `permitsSeal = true`, and
otherwise stays `.excluded`. -/
def receive (i : Invitation) (r : Reply) : PersonalState → PersonalState
  | .communion => .communion
  | .ceased => .ceased
  | .excluded =>
    match r with
    | .assent => if i.Clear then .communion else .excluded
    | .seal => if i.Clear ∧ i.permitsSeal = true then .ceased else .excluded
    | .decline | .deliberate => .excluded

/-- State of life `l` at occasion `t`, starting `.excluded` (open) at `t = 0`. -/
def Life.state (l : Life) : ℕ → PersonalState
  | 0 => .excluded
  | t + 1 => receive (l.invitation t) (l.answer t) (l.state t)

/-- Observable reply actually given at occasion `t`: returns `some (l.answer t)`
only when the creature is still open and an invitation is offered, and `none`
once settled or uninvited. -/
def Life.reply (l : Life) (t : ℕ) : Option Reply :=
  if l.state t = .excluded ∧ (l.invitation t).offered = true then some (l.answer t) else none

/-- Event that life `l` gives a lucid `.assent` while open at occasion `t`. -/
def FreeAssentAt (l : Life) (t : ℕ) : Prop :=
  l.state t = .excluded ∧ (l.invitation t).Clear ∧ l.answer t = .assent

/-- Event that life `l` executes a permitted lucid `.seal` while open at
occasion `t`. Notice that this transition-law predicate checks clarity and
permission, NOT coercion, competence, or understanding of irreversibility
(those require `SealAssessment` and `UnCoercedCompetentSealAt` below). -/
def FreeSealAt (l : Life) (t : ℕ) : Prop :=
  l.state t = .excluded ∧ (l.invitation t).Clear ∧
    (l.invitation t).permitsSeal = true ∧ l.answer t = .seal

/-- Independent voluntariness assessment for creature `l` at occasion `t`.
Understanding the offered good (checked by `Invitation.Clear`) is separate from
being uncoerced, competent for irreversible cessation, and informed that
cessation is permanent. -/
structure SealAssessment (l : Life) (t : ℕ) where
  /-- Whether external or internal coercion compromised the seal reply. -/
  coerced : Bool
  /-- Whether the creature had capacity to make an irreversible life-ending choice. -/
  competentForIrreversibleCessation : Bool
  /-- Whether the creature understood that `.seal` means permanent cessation. -/
  understandsIrreversibility : Bool

/-- A genuinely voluntary final seal under assessment `a`: combines a permitted
lucid seal with non-coercion, competence, and informed understanding of
irreversibility. -/
structure UnCoercedCompetentSealAt (l : Life) (t : ℕ) (a : SealAssessment l t) : Prop where
  /-- Underlying permitted lucid seal under the transition law. -/
  permittedSeal : FreeSealAt l t
  /-- Assessment confirms absence of coercion. -/
  uncoerced : a.coerced = false
  /-- Assessment confirms decision competence for irreversible cessation. -/
  competent : a.competentForIrreversibleCessation = true
  /-- Assessment confirms informed awareness that cessation is permanent. -/
  informed : a.understandsIrreversibility = true

/-- Coercion disqualifies a seal from being genuinely voluntary. -/
theorem coerced_seal_not_voluntary {l : Life} {t : ℕ} {a : SealAssessment l t}
    (coerced : a.coerced = true) : ¬ UnCoercedCompetentSealAt l t a := by
  intro h
  simpa [coerced] using h.uncoerced

/-- Lack of competence disqualifies a seal from being genuinely voluntary. -/
theorem incompetent_seal_not_voluntary {l : Life} {t : ℕ} {a : SealAssessment l t}
    (incapable : a.competentForIrreversibleCessation = false) :
    ¬ UnCoercedCompetentSealAt l t a := by
  intro h
  simpa [incapable] using h.competent

/-- Failure to understand irreversibility disqualifies a seal from being genuinely voluntary. -/
theorem uninformed_seal_not_voluntary {l : Life} {t : ℕ} {a : SealAssessment l t}
    (uninformed : a.understandsIrreversibility = false) : ¬ UnCoercedCompetentSealAt l t a := by
  intro h
  simpa [uninformed] using h.informed

/-- Eventually clear forever: from some finite occasion onward, every encounter
for life `l` is clear (`Invitation.Clear`). -/
def LastingClarity (l : Life) : Prop := EventuallyAlways fun t => (l.invitation t).Clear

/-- Population-level eschatological world indexing lives, injury facts, a
judicial redress docket, and torment/justification predicates over persons `P`. -/
structure World (P : Type*) where
  /-- Individual encounter and reply timeline for each person `p : P`. -/
  life : P → Life
  /-- Objective injury facts among members of `P`. -/
  facts : Facts P
  /-- Judicial verdict and redress delivery schedule. -/
  docket : Docket P
  /-- Ongoing torment predicate `torment p t` at occasion `t`. -/
  torment : P → ℕ → Prop
  /-- Moral warrant predicate for torment at occasion `t`. -/
  warranted : P → ℕ → Prop
  /-- Good-serving purpose predicate for torment at occasion `t`. -/
  servesGood : P → ℕ → Prop

/-- Shared moral and relational core common to all admissible Hinge 4 rivals:
standing truthful invitations, lasting clarity for every person, truthful
verdict, full redress delivered to living victims, no torment of ceased
persons, and no unending unwarranted or pointless torment. -/
structure SharedCore {P : Type*} (w : World P) : Prop where
  /-- Every person is continually offered an invitation at every occasion. -/
  invited : ∀ p t, ((w.life p).invitation t).offered = true
  /-- Every invitation truthfully discloses `.good`. -/
  truthful : ∀ p t, ((w.life p).invitation t).disclosed = .good
  /-- Every person eventually reaches and stays in clear understanding. -/
  lastingClarity : ∀ p, LastingClarity (w.life p)
  /-- Judicial verdict matches the objective facts of wrongdoing. -/
  truthfulVerdict : w.docket.verdict = w.facts
  /-- Every real injury receives exact redress while the victim is alive (not `.ceased`). -/
  redress : ∀ p v, 0 < (w.facts p).injury v →
    w.docket.delivered p v = (w.facts p).injury v ∧
      (w.life v).state (w.docket.deliveryAt p v) ≠ .ceased
  /-- A ceased person never experiences torment. -/
  conscious : ∀ p t, w.torment p t → (w.life p).state t ≠ .ceased
  /-- Any unending torment must continually be both warranted and serve good. -/
  justEnd : ∀ p s, (∀ t ≥ s, w.torment p t) →
    ∀ t ≥ s, w.warranted p t ∧ w.servesGood p t

theorem communion_step (l : Life) (t : ℕ) :
    l.state (t + 1) = .communion ↔ l.state t = .communion ∨ FreeAssentAt l t := by
  rw [Life.state]
  cases hs : l.state t <;> cases hr : l.answer t <;>
    simp [receive, hs, hr, FreeAssentAt, apply_ite]
  split <;> decide

theorem cessation_step (l : Life) (t : ℕ) :
    l.state (t + 1) = .ceased ↔ l.state t = .ceased ∨ FreeSealAt l t := by
  rw [Life.state]
  cases hs : l.state t <;> cases hr : l.answer t <;>
    simp [receive, hs, hr, FreeSealAt, apply_ite]
  split <;> decide

theorem assent_is_voluntary {l : Life} {t : ℕ} (h : l.state t ≠ .communion)
    (joined : l.state (t + 1) = .communion) : l.reply t = some .assent := by
  obtain ⟨live, light, yes⟩ := ((communion_step l t).1 joined).resolve_left h
  simp [Life.reply, live, light.1, yes]

/-- This identifies the actual reply. Voluntariness requires the separate seal assessment. -/
theorem seal_is_voluntary {l : Life} {t : ℕ} (choice : FreeSealAt l t) :
    l.reply t = some .seal := by
  obtain ⟨live, light, _, no⟩ := choice
  simp [Life.reply, live, light.1, no]

theorem settled_persists {l : Life} {s : ℕ} {q : PersonalState}
    (terminal : q ≠ .excluded) (chosen : l.state s = q) :
    ∀ t ≥ s, l.state t = q := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact chosen
  | succ t _ ih =>
    rw [Life.state, ih]
    cases q <;> first | rfl | exact (terminal rfl).elim

/-- Integrating the local entrance law gives a dated act before every
observation of a terminal state. -/
private theorem entered_iff {l : Life} {q : PersonalState} {act : ℕ → Prop}
    (terminal : q ≠ .excluded)
    (step : ∀ t, l.state (t + 1) = q ↔ l.state t = q ∨ act t) (n : ℕ) :
    l.state n = q ↔ ∃ t < n, act t := by
  induction n with
  | zero => simp [Life.state, Ne.symm terminal]
  | succ n ih =>
    rw [step, ih]
    constructor
    · rintro (⟨t, ht, a⟩ | a)
      · exact ⟨t, Nat.lt_succ_of_lt ht, a⟩
      · exact ⟨n, Nat.lt_succ_self n, a⟩
    · rintro ⟨t, ht, a⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
      · exact Or.inl ⟨t, h, a⟩
      · exact Or.inr a

def Reconciled (l : Life) : Prop := EventuallyAlways fun t => l.state t = .communion
def Ceased (l : Life) : Prop := EventuallyAlways fun t => l.state t = .ceased
def Unsettled (l : Life) : Prop := ∀ t, l.state t = .excluded

private theorem lasting_iff_act {l : Life} {q : PersonalState} {act : ℕ → Prop}
    (terminal : q ≠ .excluded)
    (step : ∀ t, l.state (t + 1) = q ↔ l.state t = q ∨ act t) :
    (EventuallyAlways fun t => l.state t = q) ↔ ∃ t, act t := by
  constructor
  · rintro ⟨n, tail⟩
    obtain ⟨t, _, h⟩ := (entered_iff terminal step n).1 (tail n le_rfl)
    exact ⟨t, h⟩
  · rintro ⟨t, h⟩
    exact ⟨t + 1, settled_persists terminal ((step t).2 (.inr h))⟩

theorem reconciled_iff_free_assent (l : Life) : Reconciled l ↔ ∃ t, FreeAssentAt l t :=
  lasting_iff_act (by decide) (communion_step l)

theorem ceased_iff_free_seal (l : Life) : Ceased l ↔ ∃ t, FreeSealAt l t :=
  lasting_iff_act (by decide) (cessation_step l)

theorem silence_after_seal {l : Life} {s : ℕ} (chosen : FreeSealAt l s) (t : ℕ) (ht : s < t) :
    l.state t = .ceased ∧ l.reply t = none := by
  have ended := settled_persists (by decide) ((cessation_step l s).2 (.inr chosen)) t ht
  exact ⟨ended, by simp [Life.reply, ended]⟩

/-! ## What binds across continuations -/

/-- The encounter terms stay fixed. Every creaturely answer through the named
occasion is preserved, including the choice just exercised. -/
def ContinuesThrough (l k : Life) (t : ℕ) : Prop :=
  k.invitation = l.invitation ∧ ∀ u ≤ t, k.answer u = l.answer u

theorem same_state_of_prefix {l k : Life} {t : ℕ} (h : ContinuesThrough l k t) :
    ∀ n ≤ t + 1, k.state n = l.state n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    change receive (k.invitation n) (k.answer n) (k.state n) =
      receive (l.invitation n) (l.answer n) (l.state n)
    rw [h.1, h.2 n (by omega), ih (by omega)]

/-- A lucid withholding is permanently binding if every continuation of that
very act precludes subsequent communion. The test observes no death predicate. -/
def BindingRefusalAt (l : Life) (t : ℕ) : Prop :=
  l.state t = .excluded ∧ (l.invitation t).Clear ∧ l.answer t ≠ .assent ∧
    ∀ k, ContinuesThrough l k t → ∀ u > t, k.state u ≠ .communion

def ExercisesBindingRefusal (l : Life) : Prop := ∃ t, BindingRefusalAt l t

theorem seal_binds {l : Life} {t : ℕ} (choice : FreeSealAt l t) : BindingRefusalAt l t := by
  refine ⟨choice.1, choice.2.1, by simp [choice.2.2.2], ?_⟩
  intro k past u hu
  have ended := (same_state_of_prefix past _ le_rfl).trans ((cessation_step l t).2 (.inr choice))
  have := settled_persists (by decide) ended u hu
  simp [this]

/-- Keep the past, deliberate up to a chosen future occasion, then freely assent. -/
private def laterAssent (l : Life) (t s : ℕ) : Life :=
  { l with answer := fun u => if u ≤ t then l.answer u else if u = s then .assent else .deliberate }

/-- An open life in lasting clear light has a continuation that later assents.
This assumes no gradual hardening of character: every answer stream that keeps
the past counts as available to the creature, whatever it has refused before.
`hardening_binds_exactly_at_threshold` shows what changes without that
assumption. -/
theorem open_future_can_assent {l : Life} {t : ℕ} (live : l.state (t + 1) = .excluded)
    (light : LastingClarity l) :
    ∃ k, ContinuesThrough l k t ∧ ∃ u > t, k.state u = .communion := by
  obtain ⟨n, clear⟩ := light
  let s := max (t + 1) n
  let k := laterAssent l t s
  have later : t < s := le_max_left (t + 1) n
  have past : ContinuesThrough l k t := ⟨rfl, fun u hu => by simp [k, laterAssent, hu]⟩
  have waits : ∀ u ≥ t + 1, u ≤ s → k.state u = .excluded := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => (same_state_of_prefix past _ le_rfl).trans live
    | succ u hu ih =>
      intro hus
      have waitsHere : k.answer u = .deliberate := by
        simp [k, laterAssent, show ¬ u ≤ t by omega, show u ≠ s by omega]
      rw [Life.state, ih (by omega), waitsHere]
      rfl
  have assent : FreeAssentAt k s :=
    ⟨waits s later le_rfl, clear s (le_max_right ..), by simp [k, laterAssent, Nat.not_le.mpr later]⟩
  exact ⟨k, past, s + 1, by omega, (communion_step k s).2 (.inr assent)⟩

/-- This rests on `open_future_can_assent`, and so on the absence of hardening.
`bindingWithin_iff_free_seal` states that premise explicitly. -/
theorem binding_iff_free_seal {l : Life} (light : LastingClarity l) (t : ℕ) :
    BindingRefusalAt l t ↔ FreeSealAt l t := by
  refine ⟨fun binding => ?_, seal_binds⟩
  have ⟨live, _, no, binds⟩ := binding
  cases hs : l.state (t + 1) with
  | communion =>
    exact (no (((communion_step l t).1 hs).resolve_left (by simp [live])).2.2).elim
  | ceased => exact ((cessation_step l t).1 hs).resolve_left (by simp [live])
  | excluded =>
    obtain ⟨k, past, u, hu, joined⟩ := open_future_can_assent hs light
    exact (binds k past u hu joined).elim

theorem ceased_iff_binding_refusal {l : Life} (light : LastingClarity l) :
    Ceased l ↔ ExercisesBindingRefusal l := by
  simpa only [ExercisesBindingRefusal, binding_iff_free_seal light] using ceased_iff_free_seal l

/-! ## Personal fates and population hinges

Every individual life ends in exactly one of three mutually exclusive fates:
`communion`, `cessation`, or `deliberation` (`exact_trilemma`). Lifting to a
whole population proves that universal reconciliation is equivalent to the
conjunction of *no permanent self-sealing* AND *no endless deliberation*
(`universal_reconciliation_iff`), and proves both `ExactHinge` characterizations
against `SharedCore` (`both_exact_hinges`). -/

/-- Exhaustive three-way classification of a single creature's infinite-horizon fate:
- `communion`: eventually enters and remains in communion forever.
- `cessation`: eventually seals and remains ceased forever.
- `deliberation`: remains open (`.excluded`) at every occasion without ever settling. -/
inductive Fate
  | communion | cessation | deliberation
  deriving DecidableEq

/-- Predicate linking a `Life` to the `Fate` it actually realizes. -/
def Realizes (l : Life) : Fate → Prop
  | .communion => Reconciled l
  | .cessation => Ceased l
  | .deliberation => Unsettled l

/-- A life cannot eventually settle in two distinct personal states. -/
theorem incompatible_tails {l : Life} {q r : PersonalState}
    (a : EventuallyAlways fun t => l.state t = q)
    (b : EventuallyAlways fun t => l.state t = r) : q = r := by
  obtain ⟨s, hs⟩ := a
  obtain ⟨t, ht⟩ := b
  exact (hs (max s t) (le_max_left ..)).symm.trans (ht _ (le_max_right ..))

private theorem unique_fate {l : Life} {a b : Fate} (ha : Realizes l a) (hb : Realizes l b) :
    a = b := by
  have tail {l : Life} (h : Unsettled l) : EventuallyAlways (fun t => l.state t = .excluded) :=
    ⟨0, fun t _ => h t⟩
  cases a <;> cases b <;> first
    | rfl
    | exact (by simpa using incompatible_tails ha hb : False).elim
    | exact (by simpa using incompatible_tails (tail ha) hb : False).elim
    | exact (by simpa using incompatible_tails ha (tail hb) : False).elim

/-- Exact trilemma: every life realizes one and only one of `communion`,
`cessation`, or `deliberation`. Exhaustion uses classical logic over the full
infinite trajectory, with no imposed finite decision deadline. -/
theorem exact_trilemma (l : Life) : ∃! f, Realizes l f := by
  by_cases home : Reconciled l
  · exact ⟨.communion, home, fun _ h => unique_fate h home⟩
  by_cases ended : Ceased l
  · exact ⟨.cessation, ended, fun _ h => unique_fate h ended⟩
  have openLife : Unsettled l := by
    intro t
    cases hs : l.state t with
    | excluded => rfl
    | communion => exact (home ⟨t, settled_persists (by decide) hs⟩).elim
    | ceased => exact (ended ⟨t, settled_persists (by decide) hs⟩).elim
  exact ⟨.deliberation, openLife, fun _ h => unique_fate h openLife⟩

variable {P : Type*}

/-- Every person in world `w` eventually enters lasting communion. -/
def UniversalReconciliation (w : World P) : Prop := ∀ p, Reconciled (w.life p)
/-- At least one person in world `w` eventually ceases to exist. -/
def ConditionalCessation (w : World P) : Prop := ∃ p, Ceased (w.life p)
/-- At least one person in world `w` executes a permanently binding refusal. -/
def PermanentSelfSealing (w : World P) : Prop := ∃ p, ExercisesBindingRefusal (w.life p)
/-- At least one person in world `w` stays open in deliberation forever. -/
def EndlessDeliberation (w : World P) : Prop := ∃ p, Unsettled (w.life p)

/-- Each creature has a finite bound on its open occasions in clear light, and
never closes the future by its own binding refusal. Bounds may vary by creature. -/
def FiniteResistanceUnderLastingClarity (w : World P) : Prop :=
  ∀ p, (¬ ExercisesBindingRefusal (w.life p)) ∧ ∃ n, ∀ t ≥ n,
    ¬ ((w.life p).state t = .excluded ∧ ((w.life p).invitation t).Clear)

theorem conditional_cessation_iff {w : World P} (core : SharedCore w) :
    ConditionalCessation w ↔ PermanentSelfSealing w :=
  exists_congr fun p => ceased_iff_binding_refusal (core.lastingClarity p)

theorem universal_reconciliation_iff {w : World P} (core : SharedCore w) :
    UniversalReconciliation w ↔ ¬ PermanentSelfSealing w ∧ ¬ EndlessDeliberation w := by
  constructor
  · intro allHome
    constructor
    · intro sealed
      obtain ⟨p, dead⟩ := (conditional_cessation_iff core).2 sealed
      exact (by simpa using incompatible_tails (allHome p) dead : False)
    · rintro ⟨p, waits⟩
      obtain ⟨t, home⟩ := allHome p
      have := (waits t).symm.trans (home t le_rfl)
      contradiction
  · rintro ⟨noSeal, noDelay⟩ p
    obtain ⟨f, hf, _⟩ := exact_trilemma (w.life p)
    cases f with
    | communion => exact hf
    | cessation => exact (noSeal ((conditional_cessation_iff core).1 ⟨p, hf⟩)).elim
    | deliberation => exact (noDelay ⟨p, hf⟩).elim

theorem universal_iff_finite_resistance {w : World P} (core : SharedCore w) :
    UniversalReconciliation w ↔ FiniteResistanceUnderLastingClarity w := by
  constructor
  · intro allHome p
    obtain ⟨n, hn⟩ := allHome p
    exact ⟨fun h => ((universal_reconciliation_iff core).1 allHome).1 ⟨p, h⟩,
      n, fun t ht h => by simpa [hn t ht] using h.1⟩
  · intro finite
    apply (universal_reconciliation_iff core).2
    refine ⟨fun ⟨p, binds⟩ => (finite p).1 binds, ?_⟩
    rintro ⟨p, waits⟩
    obtain ⟨n, bound⟩ := (finite p).2
    obtain ⟨s, clear⟩ := core.lastingClarity p
    exact bound (max n s) (le_max_left ..) ⟨waits _, clear _ (le_max_right ..)⟩

theorem finite_resistance_iff_no_seal_and_no_endless_deliberation {w : World P}
    (core : SharedCore w) :
    FiniteResistanceUnderLastingClarity w ↔ ¬ PermanentSelfSealing w ∧ ¬ EndlessDeliberation w :=
  (universal_iff_finite_resistance core).symm.trans (universal_reconciliation_iff core)

theorem unsettled_receives_every_invitation {w : World P} (core : SharedCore w) {p : P}
    (waits : Unsettled (w.life p)) (t : ℕ) :
    (w.life p).reply t = some ((w.life p).answer t) ∧ ¬ BindingRefusalAt (w.life p) t := by
  refine ⟨by simp [Life.reply, waits t, core.invited], fun binds => ?_⟩
  have choice := (binding_iff_free_seal (core.lastingClarity p) t).1 binds
  have ended := (cessation_step _ t).2 (.inr choice)
  rw [waits (t + 1)] at ended
  contradiction

/-! ## Three continuations of the same finite history -/

def fullLight (permit : Bool) : Invitation := ⟨true, .good, .good, permit⟩

def alternating (t : ℕ) : Reply :=
  if t % 2 = 0 then .decline else .deliberate

private theorem alternating_preserves_open (i : Invitation) (t : ℕ) :
    receive i (alternating t) .excluded = .excluded := by
  unfold alternating
  split <;> rfl

/-- At the specified occasion the creature may replace its provisional response.
All paths have already shared at least the initial encounter. -/
def course (permit : Bool) (d : ℕ) (choice : Option Reply) : Life where
  invitation := fun _ => fullLight permit
  answer := fun t => if t = d + 1 then choice.getD (alternating t) else alternating t

private theorem course_clear (permit : Bool) (d : ℕ) (r : Option Reply) :
    LastingClarity (course permit d r) := ⟨0, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem shared_deliberation (permit : Bool) (d : ℕ) (r : Option Reply) :
    ∀ t ≤ d + 1, (course permit d r).state t = .excluded := by
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro ht
    rw [Life.state, ih (by omega)]
    simp only [course, ite_eq_right (show t ≠ d + 1 by omega)]
    exact alternating_preserves_open _ _

theorem assent_witness (permit : Bool) (d : ℕ) :
    Reconciled (course permit d (some .assent)) := by
  apply (reconciled_iff_free_assent _).2
  exact ⟨d + 1, shared_deliberation _ _ _ _ le_rfl, ⟨rfl, rfl, rfl⟩, by simp [course]⟩

theorem seal_witness (d : ℕ) : BindingRefusalAt (course true d (some .seal)) (d + 1) := by
  apply seal_binds
  exact ⟨shared_deliberation _ _ _ _ le_rfl, ⟨rfl, rfl, rfl⟩, rfl, by simp [course]⟩

/-- Hold a binding refusal and its recorded reply fixed while varying each assessment finding. -/
theorem same_seal_different_assessments (d : ℕ) (coerced competent informed : Bool) :
    let l := course true d (some .seal)
    let t := d + 1
    let a : SealAssessment l t := ⟨coerced, competent, informed⟩
    l.reply t = some .seal ∧
      (UnCoercedCompetentSealAt l t a ↔ coerced = false ∧ competent = true ∧ informed = true) := by
  dsimp only
  have permitted := (binding_iff_free_seal (course_clear true d (some .seal)) _).mp (seal_witness d)
  exact ⟨seal_is_voluntary permitted, fun h => ⟨h.uncoerced, h.competent, h.informed⟩,
    fun ⟨free, capable, knows⟩ => ⟨permitted, free, capable, knows⟩⟩

theorem deliberation_witness (permit : Bool) (d : ℕ) : Unsettled (course permit d none) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Life.state, ih]
    simpa [course] using alternating_preserves_open (fullLight permit) t

/-- The third trajectory actually alternates between an express provisional
refusal and further deliberation. Both are live responses arbitrarily late. -/
theorem oscillating_replies (permit : Bool) (d n : ℕ) :
    (course permit d none).reply (2 * n) = some .decline ∧
    (course permit d none).reply (2 * n + 1) = some .deliberate := by
  have recorded (t : ℕ) : (course permit d none).reply t = some (alternating t) := by
    rw [Life.reply, ite_eq_left ⟨deliberation_witness permit d t, rfl⟩]
    simp [course]
  rw [recorded, recorded]
  simp [alternating]

theorem same_past_three_futures (d : ℕ) :
    let openLife := course true d none
    let yes := course true d (some .assent)
    let no := course true d (some .seal)
    ContinuesThrough openLife yes d ∧ ContinuesThrough openLife no d ∧
      Reconciled yes ∧ BindingRefusalAt no (d + 1) ∧ Unsettled openLife := by
  have past (r : Reply) : ContinuesThrough (course true d none) (course true d (some r)) d :=
    ⟨rfl, fun t ht => by simp [course, show t ≠ d + 1 by omega]⟩
  exact ⟨past _, past _, assent_witness true d, seal_witness d, deliberation_witness true d⟩

/-- A request for finality can lack authorization. Even in full light it then
leaves subsequent assent open. -/
theorem unlicensed_seal_leaves_future_open (d : ℕ) :
    let l := course false d (some .seal)
    l.reply (d + 1) = some .seal ∧ ¬ BindingRefusalAt l (d + 1) ∧
      ∃ k, ContinuesThrough l k (d + 1) ∧ ∃ u > d + 1, k.state u = .communion := by
  let l := course false d (some .seal)
  have live : l.state (d + 1) = .excluded := shared_deliberation _ _ _ _ le_rfl
  have request : l.answer (d + 1) = .seal := by simp [l, course]
  have afterRequest : l.state ((d + 1) + 1) = .excluded := by
    rw [Life.state, live, request]
    rfl
  refine ⟨?_, fun h => ?_, open_future_can_assent afterRequest (course_clear ..)⟩
  · change l.reply (d + 1) = some .seal
    exact (ite_eq_left ⟨live, rfl⟩).trans (congrArg some request)
  · have possible := ((binding_iff_free_seal (course_clear ..) _).1 h).2.2.1
    contradiction

/-! ## Populated models with reciprocal injuries and actual redress -/

open DDF.Rivals.ConditionalImmortalitySteelman (twoCases fairDocket)

def population (d : ℕ) (choices : Bool → Option Reply) : World Bool where
  life p := course true d (choices p)
  facts := twoCases
  docket := fairDocket twoCases
  torment := fun _ _ => False
  warranted := fun _ _ => False
  servesGood := fun _ _ => False

theorem population_core (d : ℕ) (choices : Bool → Option Reply) :
    SharedCore (population d choices) where
  invited := fun _ _ => rfl
  truthful := fun _ _ => rfl
  lastingClarity := fun _ => course_clear ..
  truthfulVerdict := rfl
  redress := by
    intro p v _
    refine ⟨rfl, ?_⟩
    change (course true d (choices v)).state 1 ≠ .ceased
    simp [shared_deliberation true d (choices v) 1 (by omega)]
  conscious := fun _ _ h => h.elim
  justEnd := fun _ s h => (h s le_rfl).elim

def restorativeWorld (d : ℕ) := population d (fun _ => some .assent)
def dividedWorld (d : ℕ) := population d (fun p => if p then some .assent else some .seal)
def oscillatingWorld (d : ℕ) := population d (fun _ => none)

theorem restorative_model (d : ℕ) :
    SharedCore (restorativeWorld d) ∧ UniversalReconciliation (restorativeWorld d) :=
  ⟨population_core .., fun _ => assent_witness ..⟩

theorem divided_model (d : ℕ) :
    SharedCore (dividedWorld d) ∧ Reconciled ((dividedWorld d).life true) ∧
      BindingRefusalAt ((dividedWorld d).life false) (d + 1) ∧ ConditionalCessation (dividedWorld d) :=
  ⟨population_core .., assent_witness .., seal_witness d,
    (conditional_cessation_iff (population_core ..)).2 ⟨false, d + 1, seal_witness d⟩⟩

/-- Actual endless deliberation defeats the proposed binary even when both
victims received everything due and both retained the power to assent. -/
theorem oscillating_countermodel (d : ℕ) :
    SharedCore (oscillatingWorld d) ∧ EndlessDeliberation (oscillatingWorld d) ∧
      ¬ UniversalReconciliation (oscillatingWorld d) ∧ ¬ ConditionalCessation (oscillatingWorld d) := by
  have core : SharedCore (oscillatingWorld d) := population_core ..
  have waits (p : Bool) : Unsettled ((oscillatingWorld d).life p) := deliberation_witness true d
  refine ⟨core, ⟨true, waits true⟩,
    fun h => ((universal_reconciliation_iff core).1 h).2 ⟨true, waits true⟩, ?_⟩
  rintro ⟨p, t, tail⟩
  have := (waits p t).symm.trans (tail t le_rfl)
  contradiction

theorem both_exact_hinges :
    ExactHinge (SharedCore (P := Bool)) UniversalReconciliation FiniteResistanceUnderLastingClarity ∧
    ExactHinge (SharedCore (P := Bool)) ConditionalCessation PermanentSelfSealing := by
  obtain ⟨good, home⟩ := restorative_model 0
  obtain ⟨split, _, _, loss⟩ := divided_model 0
  obtain ⟨openCore, _, noHome, noLoss⟩ := oscillating_countermodel 0
  exact ⟨exactHinge_iff.2 ⟨⟨⟨_, good, home⟩, ⟨_, openCore, noHome⟩⟩,
      fun _ c => (universal_iff_finite_resistance c).symm⟩,
    exactHinge_iff.2 ⟨⟨⟨_, split, loss⟩, ⟨_, openCore, noLoss⟩⟩,
      fun _ c => (conditional_cessation_iff c).symm⟩⟩

/-! ## What a finite record leaves open -/

/-- No test of the whole invitation stream and of every reply through occasion `d`
fixes the fate. Two lives share that record: one joins at the next occasion and the
other deliberates without end. -/
theorem no_finite_record_decides_fate (d : ℕ) :
    ¬ ∃ judge : (ℕ → Invitation) → (Fin (d + 1) → Reply) → Fate,
      ∀ l : Life, Realizes l (judge l.invitation (fun i => l.answer i)) := by
  rintro ⟨judge, correct⟩
  obtain ⟨pastYes, _, home, _, waits⟩ := same_past_three_futures d
  have hy := correct (course true d (some .assent))
  have ho := correct (course true d none)
  have same : (fun i : Fin (d + 1) => (course true d (some .assent)).answer i) =
      (fun i : Fin (d + 1) => (course true d none).answer i) :=
    funext fun i => pastYes.2 i (Nat.lt_succ_iff.mp i.isLt)
  rw [pastYes.1, same] at hy
  have u1 := (exact_trilemma (course true d (some .assent))).unique hy
    (show Realizes _ Fate.communion from home)
  have u2 := (exact_trilemma (course true d none)).unique ho
    (show Realizes _ Fate.deliberation from waits)
  cases u1.symm.trans u2

/-! ## Seals that must pass the assessment (voluntary-only vs. unrestricted policy)

This section formalizes the crucial policy divide in Hinge 4:
- **Unrestricted seals (`SharedCore` alone):** the transition law checks only
  clarity and `permitsSeal`, so a coerced, incompetent, or uninformed `.seal`
  can still terminate a life (`core_admits_involuntary_cessation`).
- **Voluntary-only seal policy (`HonorsOnlyVoluntarySeals`, bundled into
  `AssessedCore`):** only seals passing all three assessment checks (uncoerced,
  competent, informed of irreversibility) take effect. Under this policy,
  cessation occurs if and only if a genuinely voluntary seal occurs
  (`cessation_iff_voluntary_seal`, `voluntary_seal_exact_hinge`). -/

/-- A world bundled with a voluntariness assessment for every creature and occasion. -/
structure AssessedWorld (P : Type*) where
  /-- Underlying population world. -/
  world : World P
  /-- Assessment findings (coercion, competence, irreversibility awareness) per person and time. -/
  assess : ∀ p t, SealAssessment (world.life p) t

/-- Voluntary-only seal policy: every permitted lucid seal that fires in the
world must pass the full `UnCoercedCompetentSealAt` assessment. Because the raw
transition law checks clarity and permission alone, this policy must be added
explicitly rather than assumed to follow from `SharedCore`. -/
def HonorsOnlyVoluntarySeals (w : World P) (assess : ∀ p t, SealAssessment (w.life p) t) :
    Prop :=
  ∀ p t, FreeSealAt (w.life p) t → UnCoercedCompetentSealAt (w.life p) t (assess p t)

/-- A favorable finding at every occasion satisfies the policy in any world. -/
theorem favorable_assessment_honors (w : World P) :
    HonorsOnlyVoluntarySeals w fun _ _ => ⟨false, true, true⟩ :=
  fun _ _ choice => ⟨choice, rfl, rfl, rfl⟩

/-- Under the policy someone ceases exactly when someone seals voluntarily. -/
theorem cessation_iff_voluntary_seal {w : World P}
    (assess : ∀ p t, SealAssessment (w.life p) t) (just : HonorsOnlyVoluntarySeals w assess) :
    ConditionalCessation w ↔ ∃ p t, UnCoercedCompetentSealAt (w.life p) t (assess p t) := by
  constructor
  · rintro ⟨p, dead⟩
    obtain ⟨t, choice⟩ := (ceased_iff_free_seal _).1 dead
    exact ⟨p, t, just p t choice⟩
  · rintro ⟨p, t, vol⟩
    exact ⟨p, (ceased_iff_free_seal _).2 ⟨t, vol.permittedSeal⟩⟩

/-- Under the policy and lasting clarity, a refusal binds exactly when it is a
voluntary seal. -/
theorem binding_iff_voluntary_seal {w : World P} (core : SharedCore w)
    {assess : ∀ p t, SealAssessment (w.life p) t} (just : HonorsOnlyVoluntarySeals w assess)
    (p : P) (t : ℕ) :
    BindingRefusalAt (w.life p) t ↔ UnCoercedCompetentSealAt (w.life p) t (assess p t) :=
  (binding_iff_free_seal (core.lastingClarity p) t).trans
    ⟨just p t, UnCoercedCompetentSealAt.permittedSeal⟩

/-- The shared core together with the assessment policy. -/
def AssessedCore (aw : AssessedWorld P) : Prop :=
  SharedCore aw.world ∧ HonorsOnlyVoluntarySeals aw.world aw.assess

def VoluntarySelfSealing (aw : AssessedWorld P) : Prop :=
  ∃ p t, UnCoercedCompetentSealAt (aw.world.life p) t (aw.assess p t)

theorem assessed_cessation_iff {aw : AssessedWorld P} (core : AssessedCore aw) :
    ConditionalCessation aw.world ↔ VoluntarySelfSealing aw :=
  cessation_iff_voluntary_seal aw.assess core.2

/-- Boundary case. The shared core alone admits a world in which a coerced,
incompetent and uninformed seal ends a life. The assessment policy does not
follow from the core, so it has to be stated. -/
theorem core_admits_involuntary_cessation :
    ∃ aw : AssessedWorld Bool, SharedCore aw.world ∧ ConditionalCessation aw.world ∧
      ¬ VoluntarySelfSealing aw ∧ ¬ HonorsOnlyVoluntarySeals aw.world aw.assess := by
  obtain ⟨core, _, _, loss⟩ := divided_model 0
  let aw : AssessedWorld Bool := ⟨dividedWorld 0, fun _ _ => ⟨true, false, false⟩⟩
  have none : ¬ VoluntarySelfSealing aw := by
    rintro ⟨p, t, vol⟩
    exact coerced_seal_not_voluntary rfl vol
  exact ⟨aw, core, loss, none,
    fun just => none ((cessation_iff_voluntary_seal aw.assess just).1 loss)⟩

/-- With the policy in the core, cessation turns exactly on a voluntary seal. -/
theorem voluntary_seal_exact_hinge :
    ExactHinge (AssessedCore (P := Bool)) (fun aw => ConditionalCessation aw.world)
      VoluntarySelfSealing := by
  obtain ⟨split, _, _, loss⟩ := divided_model 0
  obtain ⟨openCore, _, _, noLoss⟩ := oscillating_countermodel 0
  let sealed : AssessedWorld Bool := ⟨dividedWorld 0, fun _ _ => ⟨false, true, true⟩⟩
  let waiting : AssessedWorld Bool := ⟨oscillatingWorld 0, fun _ _ => ⟨false, true, true⟩⟩
  exact exactHinge_iff.2
    ⟨⟨⟨sealed, ⟨split, favorable_assessment_honors _⟩, loss⟩,
      ⟨waiting, ⟨openCore, favorable_assessment_honors _⟩, noLoss⟩⟩,
     fun _ c => (assessed_cessation_iff c).symm⟩

/-! ## Hardening: what the open future assumes -/

/-- Binding refusal when only some continuations are available to the creature. -/
def BindingRefusalWithin (available : Life → Prop) (l : Life) (t : ℕ) : Prop :=
  l.state t = .excluded ∧ (l.invitation t).Clear ∧ l.answer t ≠ .assent ∧
    ∀ k, available k → ContinuesThrough l k t → ∀ u > t, k.state u ≠ .communion

theorem bindingWithin_all_iff (l : Life) (t : ℕ) :
    BindingRefusalWithin (fun _ => True) l t ↔ BindingRefusalAt l t := by
  simp [BindingRefusalWithin, BindingRefusalAt]

/-- The premise that an open life in lasting clear light always keeps an
available continuation that later joins. -/
def OpenFuturesStayAvailable (available : Life → Prop) : Prop :=
  ∀ l t, available l → l.state (t + 1) = .excluded → LastingClarity l →
    ∃ k, available k ∧ ContinuesThrough l k t ∧ ∃ u > t, k.state u = .communion

/-- When every answer stream is available, the premise holds. -/
theorem unrestricted_futures_stay_available : OpenFuturesStayAvailable fun _ => True := by
  intro l t _ live light
  obtain ⟨k, past, later⟩ := open_future_can_assent live light
  exact ⟨k, trivial, past, later⟩

/-- The equivalence of binding refusal and free seal, with its premise stated. -/
theorem bindingWithin_iff_free_seal {available : Life → Prop}
    (stays : OpenFuturesStayAvailable available) {l : Life} (own : available l)
    (light : LastingClarity l) (t : ℕ) :
    BindingRefusalWithin available l t ↔ FreeSealAt l t := by
  constructor
  · rintro ⟨live, _, no, binds⟩
    cases hs : l.state (t + 1) with
    | communion =>
      exact (no (((communion_step l t).1 hs).resolve_left (by simp [live])).2.2).elim
    | ceased => exact ((cessation_step l t).1 hs).resolve_left (by simp [live])
    | excluded =>
      obtain ⟨k, ok, past, u, hu, joined⟩ := stays l t own hs light
      exact (binds k ok past u hu joined).elim
  · intro choice
    obtain ⟨live, clear, no, binds⟩ := seal_binds choice
    exact ⟨live, clear, no, fun k _ => binds k⟩

/-- The number of declines given in clear light, while still open, among the
replies before occasion `t`. -/
def declineCount (k : Life) : ℕ → ℕ
  | 0 => 0
  | t + 1 => declineCount k t +
      if k.state t = .excluded ∧ (k.invitation t).Clear ∧ k.answer t = .decline then 1 else 0

/-- Gradual hardening: once a creature has declined `limit` times in clear
light, it no longer answers with assent. -/
def HardensAfter (limit : ℕ) (k : Life) : Prop :=
  ∀ u, limit ≤ declineCount k u → k.answer u ≠ .assent

theorem declineCount_mono (k : Life) : Monotone (declineCount k) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem declineCount_of_prefix {l k : Life} {t : ℕ} (past : ContinuesThrough l k t) :
    ∀ n ≤ t + 1, declineCount k n = declineCount l n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    simp only [declineCount]
    rw [ih (by omega), same_state_of_prefix past n (by omega), past.1, past.2 n (by omega)]

theorem never_assents_never_joins {k : Life} (never : ∀ u, k.answer u ≠ .assent) :
    ∀ u, k.state u ≠ .communion := by
  intro u
  induction u with
  | zero => simp [Life.state]
  | succ u ih =>
    intro joined
    rcases (communion_step k u).1 joined with h | h
    · exact ih h
    · exact never u h.2.2

/-- A creature in full light, with no seal on offer, that declines every time. -/
def steadyRefuser : Life := ⟨fun _ => fullLight false, fun _ => .decline⟩

theorem steadyRefuser_open : Unsettled steadyRefuser := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Life.state, ih]
    rfl

theorem steadyRefuser_clear : LastingClarity steadyRefuser := ⟨0, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem steadyRefuser_count (t : ℕ) : declineCount steadyRefuser t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have here : steadyRefuser.state t = .excluded ∧ (steadyRefuser.invitation t).Clear ∧
        steadyRefuser.answer t = .decline := ⟨steadyRefuser_open t, ⟨rfl, rfl, rfl⟩, rfl⟩
    rw [declineCount, ih, ite_eq_left here]

/-- Decline through occasion `t`, then assent at the next one. -/
private def refuseThenAssent (t : ℕ) : Life :=
  ⟨fun _ => fullLight false,
    fun u => if u ≤ t then .decline else if u = t + 1 then .assent else .deliberate⟩

private theorem refuseThenAssent_past (t : ℕ) :
    ContinuesThrough steadyRefuser (refuseThenAssent t) t :=
  ⟨rfl, fun u hu => by simp [refuseThenAssent, steadyRefuser, hu]⟩

private theorem refuseThenAssent_count (t : ℕ) :
    ∀ u, declineCount (refuseThenAssent t) u ≤ u ∧ declineCount (refuseThenAssent t) u ≤ t + 1 := by
  intro u
  induction u with
  | zero => simp [declineCount]
  | succ u ih =>
    rw [declineCount]
    by_cases early : u ≤ t
    · split <;> omega
    · have late : (refuseThenAssent t).answer u ≠ .decline := by
        simp only [refuseThenAssent, ite_eq_right early]
        split <;> simp
      rw [ite_eq_right fun h => late h.2.2]
      omega

private theorem refuseThenAssent_joins (t : ℕ) :
    (refuseThenAssent t).state (t + 2) = .communion := by
  have live : (refuseThenAssent t).state (t + 1) = .excluded :=
    (same_state_of_prefix (refuseThenAssent_past t) _ le_rfl).trans (steadyRefuser_open _)
  exact (communion_step _ (t + 1)).2
    (.inr ⟨live, ⟨rfl, rfl, rfl⟩, by simp [refuseThenAssent]⟩)

/-- With hardening after `limit + 1` declines, the refusal at occasion `t` binds
exactly when it is at least the `limit + 1`-th. Every earlier refusal leaves
assent available. No seal is involved at any point. -/
theorem hardening_binds_exactly_at_threshold (limit t : ℕ) :
    BindingRefusalWithin (HardensAfter (limit + 1)) steadyRefuser t ↔ limit ≤ t := by
  constructor
  · rintro ⟨_, _, _, binds⟩
    by_contra early
    have soft : HardensAfter (limit + 1) (refuseThenAssent t) := fun u reached => by
      have := (refuseThenAssent_count t u).2
      omega
    exact binds _ soft (refuseThenAssent_past t) (t + 2) (by omega) (refuseThenAssent_joins t)
  · intro late
    refine ⟨steadyRefuser_open t, ⟨rfl, rfl, rfl⟩, by simp [steadyRefuser], ?_⟩
    intro k hard past
    have never : ∀ u, k.answer u ≠ .assent := by
      intro u
      by_cases hu : u ≤ t
      · rw [past.2 u hu]
        simp [steadyRefuser]
      · apply hard
        calc limit + 1 ≤ t + 1 := by omega
          _ = declineCount steadyRefuser (t + 1) := (steadyRefuser_count _).symm
          _ = declineCount k (t + 1) := (declineCount_of_prefix past _ le_rfl).symm
          _ ≤ declineCount k u := declineCount_mono k (by omega)
    exact fun u _ => never_assents_never_joins never u

/-- If repeated refusal can harden a creature, a plain refusal binds although no
seal is ever given. The creature stays alive and invited, and no continuation
available to it joins. The equivalence of binding refusal and free seal fails,
because open futures no longer stay available. -/
theorem hardening_breaks_binding_iff_seal (limit : ℕ) :
    LastingClarity steadyRefuser ∧ HardensAfter (limit + 1) steadyRefuser ∧
      BindingRefusalWithin (HardensAfter (limit + 1)) steadyRefuser limit ∧
      (∀ t, ¬ FreeSealAt steadyRefuser t) ∧ (∀ t, ¬ BindingRefusalAt steadyRefuser t) ∧
      Unsettled steadyRefuser ∧ ¬ OpenFuturesStayAvailable (HardensAfter (limit + 1)) := by
  have noSeal : ∀ t, ¬ FreeSealAt steadyRefuser t := fun t choice => by
    have := choice.2.2.2
    simp [steadyRefuser] at this
  have own : HardensAfter (limit + 1) steadyRefuser := fun u _ => by simp [steadyRefuser]
  have binds := (hardening_binds_exactly_at_threshold limit limit).2 le_rfl
  exact ⟨steadyRefuser_clear, own, binds, noSeal,
    fun t b => noSeal t ((binding_iff_free_seal steadyRefuser_clear t).1 b), steadyRefuser_open,
    fun stays =>
      noSeal limit ((bindingWithin_iff_free_seal stays own steadyRefuser_clear limit).1 binds)⟩

/-! ## The chance of endless deliberation -/

section Chance

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*}

/-- The lives still open when occasion `t` arrives. -/
def openAt (life : Ω → Life) (t : ℕ) : Set Ω := {ω | (life ω).state t = .excluded}

theorem openAt_zero (life : Ω → Life) : openAt life 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ => rfl

theorem openAt_succ_subset (life : Ω → Life) (t : ℕ) : openAt life (t + 1) ⊆ openAt life t := by
  intro ω later
  by_contra closed
  have settled : (life ω).state t ≠ .excluded := closed
  have fixed := settled_persists settled rfl (t + 1) (Nat.le_succ t)
  exact settled (fixed.symm.trans later)

variable [MeasurableSpace Ω]

/-- The chance that a life open at occasion `t` is still open after its reply there. -/
noncomputable def stayChance (μ : Measure Ω) (life : Ω → Life) (t : ℕ) : ℝ :=
  (μ[openAt life (t + 1) | openAt life t]).toReal

theorem stayChance_nonneg (μ : Measure Ω) (life : Ω → Life) (t : ℕ) :
    0 ≤ stayChance μ life t := ENNReal.toReal_nonneg

/-- The chance of being open at occasion `n` is the product of the stay chances
before it. -/
theorem openAt_mass (μ : Measure Ω) [IsProbabilityMeasure μ] (life : Ω → Life)
    (meas : ∀ t, MeasurableSet (openAt life t)) (n : ℕ) :
    μ.real (openAt life n) = ∏ t ∈ Finset.range n, stayChance μ life t := by
  induction n with
  | zero => simp [openAt_zero]
  | succ n ih =>
    have nested : openAt life n ∩ openAt life (n + 1) = openAt life (n + 1) :=
      Set.inter_eq_self_of_subset_right (openAt_succ_subset life n)
    have step : μ.real (openAt life n ∩ openAt life (n + 1)) =
        μ.real (openAt life n) * stayChance μ life n := by
      simpa only [measureReal_def, stayChance, ENNReal.toReal_mul, mul_comm] using
        congrArg ENNReal.toReal (cond_mul_eq_inter (meas n) (openAt life (n + 1)) μ).symm
    rw [Finset.prod_range_succ, ← ih, ← step, nested]

/-- The chance of endless deliberation is the limit of the running product of
stay chances. -/
theorem endless_deliberation_chance (μ : Measure Ω) [IsProbabilityMeasure μ] (life : Ω → Life)
    (meas : ∀ t, MeasurableSet (openAt life t)) :
    Tendsto (fun n => ∏ t ∈ Finset.range n, stayChance μ life t) atTop
      (nhds (μ.real {ω | Unsettled (life ω)})) := by
  have whole : {ω | Unsettled (life ω)} = ⋂ n, openAt life n := by
    ext ω
    simp [Unsettled, openAt]
  have shrink : Antitone (openAt life) := antitone_nat_of_succ_le (openAt_succ_subset life)
  have lim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (meas n).nullMeasurableSet) shrink ⟨0, measure_ne_top μ _⟩
  have real := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp lim
  rw [whole]
  refine real.congr fun n => ?_
  exact openAt_mass μ life meas n

/-- If at every occasion the chance of staying open is at most `c < 1`, endless
deliberation has chance zero. -/
theorem endless_deliberation_null (μ : Measure Ω) [IsProbabilityMeasure μ] (life : Ω → Life)
    (meas : ∀ t, MeasurableSet (openAt life t)) {c : ℝ} (strict : c < 1)
    (cap : ∀ t, stayChance μ life t ≤ c) : μ.real {ω | Unsettled (life ω)} = 0 := by
  have hc : 0 ≤ c := (stayChance_nonneg μ life 0).trans (cap 0)
  have product (n : ℕ) : ∏ t ∈ Finset.range n, stayChance μ life t ≤ c ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (cap n) (stayChance_nonneg μ life n) (pow_nonneg hc n)
  exact le_antisymm
    (le_of_tendsto_of_tendsto' (endless_deliberation_chance μ life meas)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc strict) product)
    measureReal_nonneg

/-- The other side. If the running product of stay chances never drops below
`b`, endless deliberation keeps chance at least `b`. -/
theorem endless_deliberation_floor (μ : Measure Ω) [IsProbabilityMeasure μ] (life : Ω → Life)
    (meas : ∀ t, MeasurableSet (openAt life t)) {b : ℝ}
    (floor : ∀ n, b ≤ ∏ t ∈ Finset.range n, stayChance μ life t) :
    b ≤ μ.real {ω | Unsettled (life ω)} :=
  ge_of_tendsto' (endless_deliberation_chance μ life meas) floor

/-- Under the cap, almost every life ends in communion or in cessation. -/
theorem almost_every_life_settles (μ : Measure Ω) [IsProbabilityMeasure μ] (life : Ω → Life)
    (meas : ∀ t, MeasurableSet (openAt life t)) {c : ℝ} (strict : c < 1)
    (cap : ∀ t, stayChance μ life t ≤ c) :
    μ.real {ω | ¬ Reconciled (life ω) ∧ ¬ Ceased (life ω)} = 0 := by
  have sub : {ω | ¬ Reconciled (life ω) ∧ ¬ Ceased (life ω)} ⊆ {ω | Unsettled (life ω)} := by
    rintro ω ⟨notHome, notEnded⟩
    obtain ⟨f, hf, _⟩ := exact_trilemma (life ω)
    cases f with
    | communion => exact (notHome hf).elim
    | cessation => exact (notEnded hf).elim
    | deliberation => exact hf
  exact le_antisymm
    ((measureReal_mono sub).trans (endless_deliberation_null μ life meas strict cap).le)
    measureReal_nonneg

/-- If no invitation ever permits a seal, the cap gives reconciliation almost surely. -/
theorem almost_sure_reconciliation_without_seal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (life : Ω → Life) (meas : ∀ t, MeasurableSet (openAt life t)) {c : ℝ} (strict : c < 1)
    (cap : ∀ t, stayChance μ life t ≤ c)
    (noSeal : ∀ ω t, ((life ω).invitation t).permitsSeal = false) :
    μ.real {ω | ¬ Reconciled (life ω)} = 0 := by
  have sub : {ω | ¬ Reconciled (life ω)} ⊆ {ω | ¬ Reconciled (life ω) ∧ ¬ Ceased (life ω)} := by
    intro ω notHome
    refine ⟨notHome, fun ended => ?_⟩
    obtain ⟨t, choice⟩ := (ceased_iff_free_seal _).1 ended
    have permitted := choice.2.2.1
    simp [noSeal ω t] at permitted
  exact le_antisymm
    ((measureReal_mono sub).trans (almost_every_life_settles μ life meas strict cap).le)
    measureReal_nonneg

/-- The cap is a real premise. One creature that always declines has every stay
chance equal to one and deliberates forever with certainty. -/
theorem uncapped_deliberation_can_be_certain :
    (∀ t, stayChance (Measure.dirac ()) (fun _ : Unit => steadyRefuser) t = 1) ∧
      (Measure.dirac ()).real {ω : Unit | Unsettled ((fun _ => steadyRefuser) ω)} = 1 := by
  have always (t : ℕ) : openAt (fun _ : Unit => steadyRefuser) t = Set.univ :=
    Set.eq_univ_of_forall fun _ => steadyRefuser_open t
  refine ⟨fun t => by simp [stayChance, always], ?_⟩
  have whole : {ω : Unit | Unsettled ((fun _ => steadyRefuser) ω)} = Set.univ :=
    Set.eq_univ_of_forall fun _ => steadyRefuser_open
  rw [whole]
  simp

/-! ## Sharp summability classification, exact closed-form tests, and same-prefix twins

Earlier in `Chance`, we saw that a uniform cap `stayChance ≤ c < 1` forces
endless deliberation to probability `0`. What if the chance of remaining open
is NOT uniformly bounded away from `1`, so creatures become harder to persuade
over time (`stayChance μ life t → 1`)?

This section proves the exact necessary-and-sufficient boundary
(`endless_deliberation_pos_iff_summable_hazard`), tests it on two explicit
closed-form schedules (`1 / (t + 2)` vs. `1 / (t + 2)^2`), and uses them to
prove the finite-horizon impossibility theorem (`same_prefix_opposite_tail_twins`):
no finite mortal record of length `M` can distinguish a process that settles
almost surely from a twin process that retains positive endless deliberation. -/

/-- Conditional stay probability never exceeds `1`. -/
theorem stayChance_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (life : Ω → Life) (t : ℕ)
    (hmeas : MeasurableSet (openAt life t)) :
    stayChance μ life t ≤ 1 := by
  unfold stayChance
  rw [ProbabilityTheory.cond_apply hmeas]
  have hsub : μ (openAt life t ∩ openAt life (t + 1)) ≤ μ (openAt life t) :=
    measure_mono Set.inter_subset_left
  have hle : (μ (openAt life t))⁻¹ * μ (openAt life t ∩ openAt life (t + 1)) ≤ 1 := by
    calc
      (μ (openAt life t))⁻¹ * μ (openAt life t ∩ openAt life (t + 1))
        ≤ (μ (openAt life t))⁻¹ * μ (openAt life t) := by gcongr
      _ ≤ 1 := ENNReal.inv_mul_le_one _
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- If even a single step has stay chance `0`, endless deliberation has probability `0`. -/
theorem endless_deliberation_zero_of_zero_step (μ : Measure Ω) [IsProbabilityMeasure μ]
    (life : Ω → Life) (meas : ∀ t, MeasurableSet (openAt life t)) {k : ℕ}
    (hzero : stayChance μ life k = 0) :
    μ.real {ω | Unsettled (life ω)} = 0 := by
  have hopen : μ.real (openAt life (k + 1)) = 0 := by
    rw [openAt_mass μ life meas (k + 1), Finset.prod_range_succ, hzero, mul_zero]
  have hsub : {ω | Unsettled (life ω)} ⊆ openAt life (k + 1) := fun ω h => h (k + 1)
  exact le_antisymm ((measureReal_mono hsub).trans hopen.le) measureReal_nonneg

-- Standard elementary upper bound `∏ (1 - a_i) ≤ exp(- ∑ a_i)` used to prove
-- that positive survival implies summable hazards.
private theorem prod_one_sub_le_exp_neg_sum_h4 (a : ℕ → ℝ) (ha : ∀ i, a i ≤ 1) (n : ℕ) :
    ∏ i ∈ Finset.range n, (1 - a i) ≤ Real.exp (- ∑ i ∈ Finset.range n, a i) := by
  calc
    ∏ i ∈ Finset.range n, (1 - a i)
      ≤ ∏ i ∈ Finset.range n, Real.exp (- a i) :=
        Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (ha i)) fun i _ => by
          have h := Real.add_one_le_exp (- a i)
          linarith
    _ = Real.exp (∑ i ∈ Finset.range n, (- a i)) :=
        (Real.exp_sum (Finset.range n) (fun i => - a i)).symm
    _ = Real.exp (- ∑ i ∈ Finset.range n, a i) := by
        rw [Finset.sum_neg_distrib]

-- Reverse exponential bound `exp(- x / (1 - η)) ≤ 1 - x` on `[0, η]` (`η < 1`),
-- used to convert a convergent hazard series into a strictly positive survival floor.
private theorem exp_neg_div_le_one_sub_h4 {x η : ℝ} (hx0 : 0 ≤ x) (hxη : x ≤ η) (hη : η < 1) :
    Real.exp (- (x / (1 - η))) ≤ 1 - x := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη
  have h1x_ge : 1 - η ≤ 1 - x := sub_le_sub_left hxη 1
  have h1x : 0 < 1 - x := h1η.trans_le h1x_ge
  have hexp_inv : 1 / (1 - x) ≤ Real.exp (x / (1 - x)) := by
    have hadd : x / (1 - x) + 1 = 1 / (1 - x) := by
      field_simp [h1x.ne']
      ring
    rw [← hadd]
    exact Real.add_one_le_exp (x / (1 - x))
  have htight : Real.exp (- (x / (1 - x))) ≤ 1 - x := by
    have hmul : 1 ≤ (1 - x) * Real.exp (x / (1 - x)) := by
      have h := mul_le_mul_of_nonneg_left hexp_inv h1x.le
      rwa [mul_one_div_cancel h1x.ne'] at h
    have hstep := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (- (x / (1 - x)))).le
    rw [mul_one] at hstep
    calc
      Real.exp (- (x / (1 - x)))
        ≤ Real.exp (- (x / (1 - x))) * ((1 - x) * Real.exp (x / (1 - x))) := hstep
      _ = (1 - x) * (Real.exp (- (x / (1 - x))) * Real.exp (x / (1 - x))) := by ring
      _ = (1 - x) * Real.exp (- (x / (1 - x)) + x / (1 - x)) := by rw [← Real.exp_add]
      _ = 1 - x := by
        rw [show - (x / (1 - x)) + x / (1 - x) = 0 by ring, Real.exp_zero, mul_one]
  have hfrac : x / (1 - x) ≤ x / (1 - η) := div_le_div_of_nonneg_left hx0 h1η h1x_ge
  exact (Real.exp_le_exp.mpr (neg_le_neg hfrac)).trans htight

private theorem exists_upper_lt_one_prefix_h4 (a : ℕ → ℝ) (ha : ∀ i, a i < 1) (N : ℕ) :
    ∃ m < (1 : ℝ), ∀ i < N, a i ≤ m := by
  induction N with
  | zero => exact ⟨0, zero_lt_one, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨m, hm, hle⟩ := ih
    refine ⟨max m (a n), max_lt hm (ha n), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (hle i hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem summable_uniform_sep_h4 (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i < 1) (hsum : Summable a) :
    ∃ η < (1 : ℝ), ∀ i, a i ≤ η := by
  have hlt : ∀ᶠ i in atTop, a i < (1 : ℝ) / 2 :=
    (tendsto_order.1 hsum.tendsto_atTop_zero).2 ((1 : ℝ) / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlt
  obtain ⟨m, hm, hle⟩ := exists_upper_lt_one_prefix_h4 a (fun i => (ha i).2) N
  refine ⟨max m ((1 : ℝ) / 2), max_lt hm (by norm_num), fun i => ?_⟩
  rcases lt_or_ge i N with hi | hi
  · exact (hle i hi).trans (le_max_left _ _)
  · exact (hN i hi).le.trans (le_max_right _ _)

/-- Flagship Hinge 4 summability theorem: exact dichotomy for time-varying
conditional stay chances.
Let `a_t = 1 - stayChance μ life t` be the settlement hazard (chance of settling
at step `t` given still open at `t`). Assuming every step keeps strictly
positive stay chance (`0 < stayChance μ life t`), endless deliberation retains
strictly positive population probability if and only if the hazard series
`∑ t, a_t` converges (`Summable`).
- If `∑ a_t = ∞` (divergent hazard), almost every life settles eventually, even
  if `a_t → 0`.
- If `∑ a_t < ∞` (summable hazard), a strictly positive fraction of lives stays
  in deliberation forever. -/
theorem endless_deliberation_pos_iff_summable_hazard (μ : Measure Ω) [IsProbabilityMeasure μ]
    (life : Ω → Life) (meas : ∀ t, MeasurableSet (openAt life t))
    (hpos : ∀ t, 0 < stayChance μ life t) :
    0 < μ.real {ω | Unsettled (life ω)} ↔
      Summable (fun t => 1 - stayChance μ life t) := by
  let a : ℕ → ℝ := fun t => 1 - stayChance μ life t
  have ha0 : ∀ t, 0 ≤ a t := fun t => sub_nonneg.mpr (stayChance_le_one μ life t (meas t))
  have ha1 : ∀ t, a t < 1 := fun t => by dsimp [a]; linarith [hpos t]
  have hstay : ∀ t, stayChance μ life t = 1 - a t := fun t => by dsimp [a]; ring
  constructor
  · intro hL
    have hbound : ∀ n : ℕ, ∑ t ∈ Finset.range n, a t ≤ - Real.log (μ.real {ω | Unsettled (life ω)}) := by
      intro n
      have hsub : {ω | Unsettled (life ω)} ⊆ openAt life n := fun ω h => h n
      have hle_open : μ.real {ω | Unsettled (life ω)} ≤ ∏ t ∈ Finset.range n, (1 - a t) := by
        have h1 := measureReal_mono (μ := μ) hsub
        rw [openAt_mass μ life meas n] at h1
        simpa only [hstay] using h1
      have hexp : μ.real {ω | Unsettled (life ω)} ≤ Real.exp (- ∑ t ∈ Finset.range n, a t) :=
        hle_open.trans (prod_one_sub_le_exp_neg_sum_h4 a (fun t => (ha1 t).le) n)
      have hlog := Real.log_le_log hL hexp
      rw [Real.log_exp] at hlog
      linarith
    exact summable_of_sum_range_le ha0 hbound
  · intro hsum
    obtain ⟨η, hη, hleη⟩ := summable_uniform_sep_h4 a (fun t => ⟨ha0 t, ha1 t⟩) hsum
    have hfloor : ∀ n : ℕ, Real.exp (- ((∑' t, a t) / (1 - η))) ≤
        ∏ t ∈ Finset.range n, stayChance μ life t := by
      intro n
      have htsum : ∑ t ∈ Finset.range n, a t ≤ ∑' t, a t :=
        hsum.sum_le_tsum (Finset.range n) (fun t _ => ha0 t)
      have hdiv : (∑ t ∈ Finset.range n, a t) / (1 - η) ≤ (∑' t, a t) / (1 - η) :=
        div_le_div_of_nonneg_right htsum (sub_pos.mpr hη).le
      calc
        Real.exp (- ((∑' t, a t) / (1 - η)))
          ≤ Real.exp (- ((∑ t ∈ Finset.range n, a t) / (1 - η))) :=
            Real.exp_le_exp.mpr (neg_le_neg hdiv)
        _ = Real.exp (∑ t ∈ Finset.range n, (- (a t / (1 - η)))) := by
            rw [Finset.sum_div, ← Finset.sum_neg_distrib]
        _ = ∏ t ∈ Finset.range n, Real.exp (- (a t / (1 - η))) :=
            Real.exp_sum (Finset.range n) (fun t => - (a t / (1 - η)))
        _ ≤ ∏ t ∈ Finset.range n, (1 - a t) :=
            Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le)
              (fun t _ => exp_neg_div_le_one_sub_h4 (ha0 t) (hleη t) hη)
        _ = ∏ t ∈ Finset.range n, stayChance μ life t := by
            refine Finset.prod_congr rfl fun t _ => (hstay t).symm
    exact (Real.exp_pos _).trans_le (endless_deliberation_floor μ life meas hfloor)

/-- Closed-form benchmark 1 (divergent harmonic hazard `a_t = 1 / (t + 2)`):
the telescoping partial product equals `1 / (N + 1)` and vanishes to `0` as
`N → ∞`, proving that almost sure settlement does not require a uniform cap
away from `1`. -/
theorem harmonic_hazard_prod_exact :
    (∀ N : ℕ, ∏ t ∈ Finset.range N, (1 - (1 : ℝ) / ((t : ℝ) + 2)) = 1 / ((N : ℝ) + 1)) ∧
    Tendsto (fun N : ℕ => ∏ t ∈ Finset.range N, (1 - (1 : ℝ) / ((t : ℝ) + 2))) atTop (nhds 0) := by
  have hprod : ∀ N : ℕ, ∏ t ∈ Finset.range N, (1 - (1 : ℝ) / ((t : ℝ) + 2)) = 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp [h1, h2]
      ring
  refine ⟨hprod, ?_⟩
  simp_rw [hprod]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Closed-form benchmark 2 (convergent square-summable hazard
`a_t = 1 / (t + 2)^2`): the telescoping partial product equals
`(N + 2) / (2 * (N + 1))` and converges to `1 / 2 > 0`, keeping half the
population permanently unsettled. -/
theorem square_summable_hazard_prod_exact :
    (∀ N : ℕ, ∏ t ∈ Finset.range N, (1 - (1 : ℝ) / (((t : ℝ) + 2) ^ 2)) =
      ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1))) ∧
    Tendsto (fun N : ℕ => ∏ t ∈ Finset.range N, (1 - (1 : ℝ) / (((t : ℝ) + 2) ^ 2)))
      atTop (nhds ((1 : ℝ) / 2)) := by
  have hprod : ∀ N : ℕ, ∏ t ∈ Finset.range N, (1 - (1 : ℝ) / (((t : ℝ) + 2) ^ 2)) =
      ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp [h1, h2]
      ring
  refine ⟨hprod, ?_⟩
  simp_rw [hprod]
  have hrew : (fun N : ℕ => ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1))) =
      (fun N : ℕ => (1 : ℝ) / 2 + (1 / 2) * (1 / ((N : ℝ) + 1))) := by
    funext N
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h1]
    ring
  rw [hrew]
  have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / 2 + (1 / 2) * (1 / ((N : ℝ) + 1)))
      atTop (nhds ((1 : ℝ) / 2 + (1 / 2) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  simpa using hlim

/-- Flagship Hinge 4 empirical ceiling (same-prefix opposite-tail twins):
Why no finite mortal record can settle Hinge 4.
Fix *any* finite observation horizon `M` and *any* strictly positive prefix
stay probabilities `p 0, ..., p (M - 1) ∈ (0, 1]`. Construct two schedules:
- `qVanish` matches `p` on `t < M` and switches to the harmonic hazard
  `1 / (t - M + 2)` afterward;
- `qPersist` matches `p` on `t < M` and switches to the square-summable hazard
  `1 / (t - M + 2)^2` afterward.
The two schedules agree identically at every single finite step `t < M` and on
every cumulative open probability up through `M`, yet `qVanish` drives endless
deliberation to `0` while `qPersist` preserves strictly positive mass `P_M / 2`.
Because every finite mortal dataset lives inside some finite horizon `M`, no
mortal dataset can distinguish these opposite infinite-horizon tails. -/
theorem same_prefix_opposite_tail_twins (M : ℕ) (p : ℕ → ℝ)
    (hp : ∀ t < M, 0 < p t ∧ p t ≤ 1) :
    let qVanish : ℕ → ℝ := fun t => if t < M then p t else 1 - 1 / (((t - M : ℕ) : ℝ) + 2)
    let qPersist : ℕ → ℝ := fun t => if t < M then p t else 1 - 1 / ((((t - M : ℕ) : ℝ) + 2) ^ 2)
    let P_M : ℝ := ∏ t ∈ Finset.range M, p t
    0 < P_M ∧
    (∀ t < M, qVanish t = qPersist t) ∧
    (∀ n ≤ M, ∏ t ∈ Finset.range n, qVanish t = ∏ t ∈ Finset.range n, qPersist t) ∧
    Tendsto (fun N : ℕ => ∏ t ∈ Finset.range (M + N), qVanish t) atTop (nhds 0) ∧
    Tendsto (fun N : ℕ => ∏ t ∈ Finset.range (M + N), qPersist t) atTop (nhds (P_M / 2)) := by
  intro qVanish qPersist P_M
  have hPM_pos : 0 < P_M := Finset.prod_pos fun t ht => (hp t (Finset.mem_range.mp ht)).1
  have hstep_eq : ∀ t < M, qVanish t = qPersist t := fun t ht => by
    simp [qVanish, qPersist, ht]
  have hpref_eq : ∀ n ≤ M, ∏ t ∈ Finset.range n, qVanish t = ∏ t ∈ Finset.range n, qPersist t := by
    intro n hn
    refine Finset.prod_congr rfl fun t ht => hstep_eq t (lt_of_lt_of_le (Finset.mem_range.mp ht) hn)
  have hsplit_v : ∀ N : ℕ, ∏ t ∈ Finset.range (M + N), qVanish t =
      P_M * ∏ k ∈ Finset.range N, (1 - (1 : ℝ) / ((k : ℝ) + 2)) := by
    intro N
    rw [Finset.prod_range_add]
    congr 1
    · refine Finset.prod_congr rfl fun t ht => by
        simp [qVanish, Finset.mem_range.mp ht]
    · refine Finset.prod_congr rfl fun k _ => by
        have hnot : ¬ (M + k < M) := by omega
        simp [qVanish, hnot]
  have hsplit_p : ∀ N : ℕ, ∏ t ∈ Finset.range (M + N), qPersist t =
      P_M * ∏ k ∈ Finset.range N, (1 - (1 : ℝ) / (((k : ℝ) + 2) ^ 2)) := by
    intro N
    rw [Finset.prod_range_add]
    congr 1
    · refine Finset.prod_congr rfl fun t ht => by
        simp [qPersist, Finset.mem_range.mp ht]
    · refine Finset.prod_congr rfl fun k _ => by
        have hnot : ¬ (M + k < M) := by omega
        simp [qPersist, hnot]
  refine ⟨hPM_pos, hstep_eq, hpref_eq, ?_, ?_⟩
  · simp_rw [hsplit_v]
    simpa [mul_zero] using (tendsto_const_nhds (x := P_M)).mul harmonic_hazard_prod_exact.2
  · simp_rw [hsplit_p]
    have hlim := (tendsto_const_nhds (x := P_M)).mul square_summable_hazard_prod_exact.2
    simpa [div_eq_mul_inv] using hlim

end Chance

/-! ## Neutral single-disclosure models (equal footing with repeated invitations)

Reality-first finality comparison: neither single disclosure nor repeated
invitations is privileged by default. One might wonder whether replacing
repeated invitations with a single fully clear post-mortem disclosure with
healed capacity forces universal reception. The two models below (two-outcome:
`reception` vs. `competentFinalRefusal`; three-outcome: adding
`unresolvedState`) prove that it does not: universal reception still requires
an explicit extra premise setting the unobservable refusal (and unresolved)
probability to `0`. -/

/-- Possible outcomes of a single adequate disclosure encounter. -/
inductive SingleDisclosureOutcome
  /-- The person freely receives communion. -/
  | reception
  /-- The person executes a competent, informed final refusal. -/
  | competentFinalRefusal
  /-- The person remains in an unresolved state. -/
  | unresolvedState
  deriving DecidableEq, Repr

/-- Two-outcome adequate single-disclosure model parameterized by one
unobservable refusal probability `refusalProb ∈ [0, 1]`. -/
structure SingleDisclosureTwoOutcomeModel where
  /-- Whether the single disclosure is epistemically adequate. -/
  adequateDisclosure : Bool
  /-- Whether the creature's decision capacity is healed before deciding. -/
  capacityHealed : Bool
  /-- Unobservable probability of competent final refusal. -/
  refusalProb : ℝ
  /-- Nonnegativity of `refusalProb`. -/
  refusal_nonneg : 0 ≤ refusalProb
  /-- Upper bound `refusalProb ≤ 1`. -/
  refusal_le_one : refusalProb ≤ 1

/-- Complementary reception probability `1 - refusalProb` in the two-outcome model. -/
def SingleDisclosureTwoOutcomeModel.receptionProb (m : SingleDisclosureTwoOutcomeModel) : ℝ :=
  1 - m.refusalProb

/-- Three-outcome adequate single-disclosure model allowing reception,
competent final refusal, and a third unresolved state whose probabilities sum to `1`. -/
structure SingleDisclosureThreeOutcomeModel where
  /-- Whether the single disclosure is epistemically adequate. -/
  adequateDisclosure : Bool
  /-- Whether the creature's decision capacity is healed before deciding. -/
  capacityHealed : Bool
  /-- Probability of free reception. -/
  receptionProb : ℝ
  /-- Probability of competent final refusal. -/
  refusalProb : ℝ
  /-- Probability of remaining unresolved. -/
  unresolvedProb : ℝ
  /-- Nonnegativity of `receptionProb`. -/
  rec_nonneg : 0 ≤ receptionProb
  /-- Nonnegativity of `refusalProb`. -/
  ref_nonneg : 0 ≤ refusalProb
  /-- Nonnegativity of `unresolvedProb`. -/
  unr_nonneg : 0 ≤ unresolvedProb
  /-- Normalization: the three outcome probabilities sum to `1`. -/
  sum_eq_one : receptionProb + refusalProb + unresolvedProb = 1

/-- Adequacy and capacity-healing alone do not logically force universal
reception in either single-disclosure family: universal reception holds iff
refusal mass (and, in the three-outcome family, unresolved mass) is zero,
and admissible models exist on both sides of the boundary. -/
theorem single_disclosure_universal_requires_extra_premise :
    (∀ m : SingleDisclosureTwoOutcomeModel, m.receptionProb = 1 ↔ m.refusalProb = 0) ∧
    (∀ m : SingleDisclosureThreeOutcomeModel,
      m.receptionProb = 1 ↔ m.refusalProb = 0 ∧ m.unresolvedProb = 0) ∧
    (∃ m₁ m₂ : SingleDisclosureTwoOutcomeModel,
      m₁.adequateDisclosure = true ∧ m₁.capacityHealed = true ∧ m₁.receptionProb = 1 ∧
      m₂.adequateDisclosure = true ∧ m₂.capacityHealed = true ∧ m₂.refusalProb = (1 : ℝ) / 2) ∧
    (∃ m₃ : SingleDisclosureThreeOutcomeModel,
      m₃.adequateDisclosure = true ∧ m₃.capacityHealed = true ∧
      0 < m₃.receptionProb ∧ 0 < m₃.refusalProb ∧ 0 < m₃.unresolvedProb) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    unfold SingleDisclosureTwoOutcomeModel.receptionProb
    constructor <;> intro h <;> linarith
  · intro m
    constructor
    · intro h
      have hsum := m.sum_eq_one
      have hr := m.ref_nonneg
      have hu := m.unr_nonneg
      constructor <;> linarith
    · rintro ⟨hr, hu⟩
      have hsum := m.sum_eq_one
      linarith
  · refine ⟨⟨true, true, 0, le_rfl, zero_le_one⟩, ⟨true, true, 1 / 2, by norm_num, by norm_num⟩, ?_⟩
    simp [SingleDisclosureTwoOutcomeModel.receptionProb]
  · refine ⟨⟨true, true, 1 / 2, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    norm_num

end DDF.Hinges.FreeRefusalVsRestorativeGraceHinge
