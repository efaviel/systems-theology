import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Defs

/-!
# Universal reconciliation and rational freedom

A creature can take a limited good as ultimate, see through that mistake, and still
delay assent. The intellect's apparent end, the will's own answer, and the terms on
which communion is offered are independently variable. Time counts occasions in the
life of the same creature. A natural number ranks the remaining impediments to sight.
-/

namespace DDF.Rivals.UniversalReconciliationSteelman

/-- A substitute is a limited good treated as ultimate. The disorder lies in what
the will takes that good to be. -/
inductive End
  | good | substitute
  deriving DecidableEq

/-- The creature's own endorsement. Outward compliance alone counts as withholding it. -/
inductive Answer
  | consent | withhold
  deriving DecidableEq

structure FiniteRationalWill where
  obstruction : ℕ → ℕ
  illumination : ℕ → Prop
  appearsUltimate : ℕ → End → Prop
  rationalAim : ℕ → End
  answer : ℕ → Answer

/-- Even disordered pursuit seeks something under the appearance of a final good. -/
def TeleologicalAttraction (w : FiniteRationalWill) : Prop :=
  ∀ t, w.appearsUltimate t (w.rationalAim t)

/-- Grace returns after every date. With impediments gone, the disclosure identifies
the true final good. The second clause describes perception, leaving the answer open. -/
structure UnendingTruthfulGrace (w : FiniteRationalWill) : Prop where
  returns : ∀ s, ∃ t ≥ s, w.illumination t
  truthful : ∀ t, w.obstruction t = 0 → ∀ e, w.appearsUltimate t e ↔ e = .good

/-- A sufficient account of purification. The rank counts outstanding impediments.
Each encounter removes at least one while any remain. No rate of encounters is fixed. -/
structure RestorativeJudgment (w : FiniteRationalWill) : Prop where
  retained : Antitone w.obstruction
  purifies : ∀ t, w.illumination t → 0 < w.obstruction t →
    w.obstruction (t + 1) < w.obstruction t

/-- The Good appears as a final end and the creature actually aims at it. -/
def RecognizesGood (w : FiniteRationalWill) (t : ℕ) : Prop :=
  w.appearsUltimate t .good ∧ w.rationalAim t = .good

def Lucid (w : FiniteRationalWill) (t : ℕ) : Prop :=
  w.obstruction t = 0 ∧ RecognizesGood w t

/-- A limited good can be attractive. Treating it as ultimate witnesses a privation
of sight, provided rational desire and truthful disclosure work as specified. -/
theorem aiming_at_substitute_requires_obstruction {w : FiniteRationalWill}
    (aim : TeleologicalAttraction w) (grace : UnendingTruthfulGrace w) {t : ℕ}
    (mistake : w.rationalAim t = .substitute) : 0 < w.obstruction t := by
  apply Nat.pos_of_ne_zero
  intro clear
  have trueAim := (grace.truthful t clear _).1 (aim t)
  simp [mistake] at trueAim

/-- The volitional hinge concerns a whole future in full light. A present refusal,
even a lucid one, is compatible with it. -/
def NoClearEyedFinalChoiceOfEvil (w : FiniteRationalWill) : Prop :=
  ∀ s, (∀ t ≥ s, Lucid w t) → ¬ (∀ t ≥ s, w.answer t = .withhold)

/-- Well-founded descent suffices for the hinge. Its interpretation depends on
where the proposed ordering and its decrease come from. -/
theorem no_final_refusal_of_wellFounded_deliberation {w : FiniteRationalWill}
    {Grounds : Type*} {smaller : Grounds → Grounds → Prop}
    (remaining : ℕ → Grounds) (wf : WellFounded smaller)
    (reconsiders : ∀ t, Lucid w t → w.answer t = .withhold →
      ∃ u > t, smaller (remaining u) (remaining t)) : NoClearEyedFinalChoiceOfEvil w := by
  intro s sight refuses
  have impossible (g : Grounds) : (∃ t ≥ s, remaining t = g) → False := by
    induction g using wf.induction with
    | h g ih =>
      rintro ⟨t, ht, rfl⟩
      obtain ⟨u, htu, drop⟩ := reconsiders t (sight t ht) (refuses t ht)
      exact ih _ drop ⟨u, Nat.le_trans ht (Nat.le_of_lt htu), rfl⟩
  exact impossible _ ⟨s, le_rfl, rfl⟩

/-- A rank chosen after observing the answers can encode the hinge exactly. Give
rank one to lucid withholdings and zero to every other occasion. -/
theorem hinge_iff_two_valued_descent (w : FiniteRationalWill) :
    NoClearEyedFinalChoiceOfEvil w ↔
      ∃ rank : ℕ → ℕ, (∀ t, rank t = 0 ∨ rank t = 1) ∧
        ∀ t, Lucid w t → w.answer t = .withhold → ∃ u > t, rank u < rank t := by
  classical
  constructor
  · intro hinge
    let postpones := fun t => Lucid w t ∧ w.answer t = .withhold
    let rank := fun t => if postpones t then 1 else 0
    refine ⟨rank, fun t => by by_cases h : postpones t <;> simp [rank, h], ?_⟩
    intro t clear hold
    have later : ∃ u ≥ t + 1, ¬ postpones u := by
      by_contra none
      have all (u : ℕ) (hu : u ≥ t + 1) : postpones u := by
        by_contra h
        exact none ⟨u, hu, h⟩
      exact hinge (t + 1) (fun u hu => (all u hu).1) (fun u hu => (all u hu).2)
    obtain ⟨u, htu, hu⟩ := later
    exact ⟨u, htu, by simp [rank, hu, show postpones t from ⟨clear, hold⟩]⟩
  · rintro ⟨rank, _, decreases⟩
    exact no_final_refusal_of_wellFounded_deliberation rank Nat.lt_wfRel.wf decreases

/-- Each entry identifies a concrete reservation, such as a remembered injury.
At each scheduled review the first outstanding reservation is resolved. The list
and the calendar specify the whole process before any answers are supplied. -/
structure ReviewPlan where
  reservations : List ℕ
  review : ℕ → Bool

namespace ReviewPlan

def reviewsBefore (plan : ReviewPlan) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if plan.review t then plan.reviewsBefore t + 1 else plan.reviewsBefore t

def pending (plan : ReviewPlan) (t : ℕ) : List ℕ :=
  plan.reservations.drop (plan.reviewsBefore t)

def Recurring (plan : ReviewPlan) : Prop := ∀ s, ∃ t ≥ s, plan.review t = true

private theorem reviewsBefore_mono (plan : ReviewPlan) : Monotone plan.reviewsBefore := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    simp only [reviewsBefore]
    split <;> omega

/-- At the next review at least one more entry has been addressed than at the
starting date. This decrease depends only on the calendar and the initial list. -/
theorem review_reduces_pending {plan : ReviewPlan} (recurs : plan.Recurring) {t : ℕ}
    (outstanding : plan.pending t ≠ []) :
    ∃ u > t, (plan.pending u).length < (plan.pending t).length := by
  obtain ⟨v, htv, visit⟩ := recurs t
  have count := plan.reviewsBefore_mono htv
  have positive : 0 < (plan.pending t).length := List.length_pos_iff.mpr outstanding
  refine ⟨v + 1, by omega, ?_⟩
  simp only [pending, List.length_drop, reviewsBefore, visit, ite_true] at positive ⊢
  omega

theorem eventually_resolved {plan : ReviewPlan} (recurs : plan.Recurring) :
    ∃ s, ∀ t ≥ s, plan.pending t = [] := by
  have reach (n : ℕ) : ∃ t, n ≤ plan.reviewsBefore t := by
    induction n with
    | zero => exact ⟨0, le_rfl⟩
    | succ n ih =>
      obtain ⟨t, hn⟩ := ih
      obtain ⟨v, htv, visit⟩ := recurs t
      exact ⟨v + 1, by simpa [reviewsBefore, visit] using hn.trans (plan.reviewsBefore_mono htv)⟩
  obtain ⟨s, done⟩ := reach plan.reservations.length
  exact ⟨s, fun _ ht => List.drop_eq_nil_iff.mpr (done.trans (plan.reviewsBefore_mono ht))⟩

end ReviewPlan

/-- The substantive volitional premise is that lucid delay requires an unresolved
reservation. A creature may assent while reservations remain. -/
def DelayRequiresGround (w : FiniteRationalWill) (plan : ReviewPlan) : Prop :=
  ∀ t, Lucid w t → w.answer t = .withhold → plan.pending t ≠ []

theorem hinge_of_review (w : FiniteRationalWill) (plan : ReviewPlan) (recurs : plan.Recurring)
    (grounded : DelayRequiresGround w plan) : NoClearEyedFinalChoiceOfEvil w := by
  apply no_final_refusal_of_wellFounded_deliberation (fun t => (plan.pending t).length) Nat.lt_wfRel.wf
  exact fun t clear hold => ReviewPlan.review_reduces_pending recurs (grounded t clear hold)

/-- For the stronger conclusion of lasting communion, lucid assent endures while
full sight endures. The first free assent can be proved without this premise. -/
def FidelityOfLucidAssent (w : FiniteRationalWill) : Prop :=
  ∀ s, (∀ t ≥ s, Lucid w t) → w.answer s = .consent → ∀ t ≥ s, w.answer t = .consent

/-- Test the reception of either response at the same occasion, including the response
the creature did not give. The policy has no operation for choosing the will's answer. -/
abbrev Reception := ℕ → Answer → Prop

def WelcomesConsent (p : Reception) : Prop := ∀ t, p t .consent

def NonCoercion (p : Reception) : Prop := ∀ t, ¬ p t .withhold

def byConsent : Reception := fun _ a => a = .consent

theorem reception_by_consent : WelcomesConsent byConsent ∧ NonCoercion byConsent :=
  ⟨fun _ => rfl, fun _ => by simp [byConsent]⟩

def ReceivedAssentAt (w : FiniteRationalWill) (p : Reception) (t : ℕ) : Prop :=
  w.answer t = .consent ∧ p t (w.answer t)

def FreeCommunionAt (w : FiniteRationalWill) (p : Reception) (t : ℕ) : Prop :=
  ReceivedAssentAt w p t ∧ RecognizesGood w t ∧ ¬ p t .withhold

def FreelyReconciled (w : FiniteRationalWill) (p : Reception) : Prop :=
  ∃ s, ∀ t ≥ s, FreeCommunionAt w p t

variable {w : FiniteRationalWill} {p : Reception}

/-- With a consent-respecting welcome, communion requires both the creature's
endorsement and the recognized Good as its object. -/
theorem freeCommunionAt_iff_recognized_consent (welcome : WelcomesConsent p)
    (free : NonCoercion p) (t : ℕ) :
    FreeCommunionAt w p t ↔ w.answer t = .consent ∧ RecognizesGood w t := by
  refine ⟨fun joined => ⟨joined.1.1, joined.2.1⟩, ?_⟩
  rintro ⟨yes, good⟩
  exact ⟨⟨yes, yes ▸ welcome t⟩, good, free t⟩

/-- The next encounter would lower any positive minimum, so the least attained rank
is zero. This uses the efficacy of judgment as well as the finite rank at each date. -/
theorem eventually_lucid (aim : TeleologicalAttraction w) (grace : UnendingTruthfulGrace w)
    (judgment : RestorativeJudgment w) : ∃ s, ∀ t ≥ s, Lucid w t := by
  classical
  have attained : ∃ k, ∃ t, w.obstruction t = k := ⟨_, 0, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec attained
  have lower (t : ℕ) : Nat.find attained ≤ w.obstruction t := Nat.find_min' attained ⟨t, rfl⟩
  obtain ⟨u, hsu, visit⟩ := grace.returns s
  have cap := judgment.retained hsu
  have clear : w.obstruction u = 0 := by
    by_contra h
    have drop := judgment.purifies u visit (Nat.pos_of_ne_zero h)
    have bound := lower (u + 1)
    omega
  refine ⟨u, fun t hut => ?_⟩
  have ht : w.obstruction t = 0 := Nat.eq_zero_of_le_zero (clear ▸ judgment.retained hut)
  exact ⟨ht, (grace.truthful t ht _).2 rfl, (grace.truthful t ht _).1 (aim t)⟩

/-- Past any proposed date there is a lucid, free yes, even without a fidelity premise. -/
theorem free_assent_after (light : ∃ s, ∀ t ≥ s, Lucid w t)
    (hinge : NoClearEyedFinalChoiceOfEvil w) (welcome : WelcomesConsent p)
    (free : NonCoercion p) (date : ℕ) :
    ∃ s ≥ date, (∀ t ≥ s, Lucid w t) ∧ FreeCommunionAt w p s := by
  obtain ⟨start, sight⟩ := light
  let d := max start date
  have tail : ∀ t ≥ d, Lucid w t := fun _ ht => sight _ (Nat.le_trans (Nat.le_max_left start date) ht)
  obtain ⟨s, hs⟩ := not_forall.mp (hinge d tail)
  obtain ⟨hds, answer⟩ := Classical.not_imp.mp hs
  have yes : w.answer s = .consent := by
    cases h : w.answer s <;> simp_all
  exact ⟨s, Nat.le_trans (Nat.le_max_right start date) hds, fun _ ht => tail _ (Nat.le_trans hds ht),
    (freeCommunionAt_iff_recognized_consent welcome free s).2 ⟨yes, (tail s hds).2⟩⟩

/-- With durable clarity, fidelity, and a consent-respecting welcome fixed, exclusion
of a whole future of lucid refusal is both necessary and sufficient. -/
theorem freelyReconciled_iff_noClearEyedFinalChoice (light : ∃ s, ∀ t ≥ s, Lucid w t)
    (fidelity : FidelityOfLucidAssent w) (welcome : WelcomesConsent p)
    (free : NonCoercion p) : FreelyReconciled w p ↔ NoClearEyedFinalChoiceOfEvil w := by
  constructor
  · rintro ⟨s, joined⟩ d _ refuses
    have yes := (joined (max s d) (le_max_left ..)).1.1
    rw [refuses _ (le_max_right ..)] at yes
    contradiction
  · intro hinge
    obtain ⟨s, _, sight, entry⟩ := free_assent_after light hinge welcome free 0
    refine ⟨s, fun t ht => ?_⟩
    have yes := fidelity s sight entry.1.1 t ht
    exact (freeCommunionAt_iff_recognized_consent welcome free t).2 ⟨yes, (sight t ht).2⟩

/-- These background premises make no assertion about whether a creature ever consents. -/
structure Background (w : FiniteRationalWill) : Prop where
  attraction : TeleologicalAttraction w
  grace : UnendingTruthfulGrace w
  judgment : RestorativeJudgment w
  fidelity : FidelityOfLucidAssent w

theorem universal_free_reconciliation {Creature : Type*} (life : Creature → FiniteRationalWill)
    (background : ∀ c, Background (life c)) (hinge : ∀ c, NoClearEyedFinalChoiceOfEvil (life c))
    (welcome : WelcomesConsent p) (free : NonCoercion p) :
    ∀ c, FreelyReconciled (life c) p := by
  intro c
  obtain ⟨aim, grace, judgment, fidelity⟩ := background c
  exact (freelyReconciled_iff_noClearEyedFinalChoice (eventually_lucid aim grace judgment)
    fidelity welcome free).2 (hinge c)

/-- On a stronger account of rational freedom, withholding requires some limited
good still to appear ultimate. This excludes even a temporary refusal in full light. -/
def WithholdingRequiresApparentSubstitute (w : FiniteRationalWill) : Prop :=
  ∀ t, w.answer t = .withhold → w.appearsUltimate t .substitute

theorem assent_after_purification (grace : UnendingTruthfulGrace w)
    (motive : WithholdingRequiresApparentSubstitute w) {t : ℕ} (clear : w.obstruction t = 0) :
    w.answer t = .consent := by
  cases answer : w.answer t with
  | consent => rfl
  | withhold => exact End.noConfusion ((grace.truthful t clear _).1 (motive t answer))

theorem reconciliation_of_rational_freedom (aim : TeleologicalAttraction w)
    (grace : UnendingTruthfulGrace w) (judgment : RestorativeJudgment w)
    (motive : WithholdingRequiresApparentSubstitute w) (welcome : WelcomesConsent p)
    (free : NonCoercion p) : FreelyReconciled w p := by
  obtain ⟨s, sight⟩ := eventually_lucid aim grace judgment
  refine ⟨s, fun t ht => ?_⟩
  have yes := assent_after_purification grace motive (sight t ht).1
  exact (freeCommunionAt_iff_recognized_consent welcome free t).2 ⟨yes, (sight t ht).2⟩

/-! ## Actual purification and arbitrarily delayed consent -/

private def apparentEnd (depth t : ℕ) : End := if t < depth then .substitute else .good

/-- The same intellectual history can accompany different exercises of the will. -/
def undergoingHealing (depth : ℕ) (respond : ℕ → Answer) : FiniteRationalWill where
  obstruction t := depth - t
  illumination _ := True
  appearsUltimate t e := e = apparentEnd depth t
  rationalAim := apparentEnd depth
  answer := respond

private theorem healing_attraction (depth : ℕ) (respond : ℕ → Answer) :
    TeleologicalAttraction (undergoingHealing depth respond) := fun _ => rfl

private theorem healing_grace (depth : ℕ) (respond : ℕ → Answer) :
    UnendingTruthfulGrace (undergoingHealing depth respond) := by
  refine ⟨fun s => ⟨s, le_rfl, trivial⟩, ?_⟩
  intro t clear e
  change depth - t = 0 at clear
  simp [undergoingHealing, apparentEnd, show ¬ t < depth by omega]

private theorem healing_judgment (depth : ℕ) (respond : ℕ → Answer) :
    RestorativeJudgment (undergoingHealing depth respond) := by
  constructor
  · intro a b hab
    exact Nat.sub_le_sub_left hab depth
  · intro t _ h
    change 0 < depth - t at h
    change depth - (t + 1) < depth - t
    omega

/-- Full sight starts a daily review of distinct, individually identified concerns. -/
private def pilgrimageReviews (depth delay : ℕ) : ReviewPlan where
  reservations := List.range delay
  review t := decide (depth ≤ t)

def pilgrimage (depth delay : ℕ) : FiniteRationalWill :=
  undergoingHealing depth fun t =>
    if depth ≤ t ∧ (pilgrimageReviews depth delay).pending t = [] then .consent else .withhold

private theorem pilgrimage_review_count (depth delay t : ℕ) :
    (pilgrimageReviews depth delay).reviewsBefore t = t - depth := by
  induction t with
  | zero => simp [ReviewPlan.reviewsBefore]
  | succ t ih =>
    simp only [ReviewPlan.reviewsBefore, ih]
    by_cases hasSight : depth ≤ t <;> simp [pilgrimageReviews, hasSight] <;> omega

/-- The date of assent is calculated from the reviews and the original concerns. -/
theorem pilgrimage_answer (depth delay t : ℕ) :
    (pilgrimage depth delay).answer t = if depth + delay ≤ t then .consent else .withhold := by
  have ready : (depth ≤ t ∧ (pilgrimageReviews depth delay).pending t = []) ↔ depth + delay ≤ t := by
    rw [ReviewPlan.pending, List.drop_eq_nil_iff, pilgrimage_review_count]
    change depth ≤ t ∧ (List.range delay).length ≤ t - depth ↔ _
    rw [List.length_range]
    omega
  simp only [pilgrimage, undergoingHealing, ready]

theorem pilgrimage_background (depth delay : ℕ) : Background (pilgrimage depth delay) := by
  refine ⟨healing_attraction _ _, healing_grace _ _, healing_judgment _ _, ?_⟩
  intro s _ yes t hst
  simp [pilgrimage_answer] at yes ⊢
  omega

theorem pilgrimage_hinge (depth delay : ℕ) : NoClearEyedFinalChoiceOfEvil (pilgrimage depth delay) := by
  apply hinge_of_review _ (pilgrimageReviews depth delay)
  · intro s
    exact ⟨max s depth, le_max_left .., decide_eq_true (le_max_right s depth)⟩
  · intro t clear hold empty
    have noObstruction : depth - t = 0 := clear.1
    simp [pilgrimage, undergoingHealing, show depth ≤ t by omega, empty] at hold

/-- The stronger account fits immediate lucid assent. Every positive delay supplies
a lucid withholding with no apparent substitute and separates the two accounts. -/
theorem pilgrimage_requires_substitute_iff (depth delay : ℕ) :
    WithholdingRequiresApparentSubstitute (pilgrimage depth delay) ↔ delay = 0 := by
  constructor
  · intro motive
    by_contra delayed
    have hold : (pilgrimage depth delay).answer depth = .withhold := by
      simp [pilgrimage_answer, show ¬ depth + delay ≤ depth by omega]
    have substitute := motive depth hold
    simp [pilgrimage, undergoingHealing, apparentEnd] at substitute
  · rintro rfl t hold
    have early : t < depth := by simpa [pilgrimage_answer] using hold
    simp [pilgrimage, undergoingHealing, apparentEnd, early]

/-- An immediate yes while pursuing a substitute is received under the consent
policy. Even a life satisfying the background and hinge lacks communion then. -/
theorem misdirected_assent_is_received : ∃ w, Background w ∧ NoClearEyedFinalChoiceOfEvil w ∧
    0 < w.obstruction 0 ∧ w.rationalAim 0 = .substitute ∧ ReceivedAssentAt w byConsent 0 ∧
    ¬ FreeCommunionAt w byConsent 0 := by
  let w := undergoingHealing 1 (fun _ => .consent)
  refine ⟨w, ⟨healing_attraction _ _, healing_grace _ _, healing_judgment _ _,
    fun _ _ _ _ _ => rfl⟩, ?_, by decide, rfl, ⟨rfl, rfl⟩, ?_⟩
  · intro s _ holds
    exact Answer.noConfusion (holds s le_rfl)
  · intro joined
    exact End.noConfusion joined.2.1.2

/-- For every amount of actual error and every further delay in full light, the
creature freely consents at precisely the specified date and remains in communion. -/
theorem pilgrimage_witness (depth delay : ℕ) :
    Background (pilgrimage depth delay) ∧ NoClearEyedFinalChoiceOfEvil (pilgrimage depth delay) ∧
    (∀ t < depth, (pilgrimage depth delay).rationalAim t = .substitute ∧
      (pilgrimage depth delay).obstruction (t + 1) < (pilgrimage depth delay).obstruction t) ∧
    (∀ t ≥ depth, Lucid (pilgrimage depth delay) t) ∧
    (∀ t, FreeCommunionAt (pilgrimage depth delay) byConsent t ↔ depth + delay ≤ t) := by
  refine ⟨pilgrimage_background .., pilgrimage_hinge depth delay, ?_, ?_, ?_⟩
  · intro t ht
    simp [pilgrimage, undergoingHealing, apparentEnd, ht]
    omega
  · intro t ht
    simp [Lucid, RecognizesGood, pilgrimage, undergoingHealing, apparentEnd, Nat.sub_eq_zero_of_le ht,
      Nat.not_lt_of_ge ht]
  · intro t
    constructor
    · intro joined
      simpa [pilgrimage_answer] using joined.1.1
    · intro ready
      have yes : (pilgrimage depth delay).answer t = .consent := by simp [pilgrimage_answer, ready]
      refine ⟨⟨yes, yes⟩, ?_, reception_by_consent.2 _⟩
      simp [RecognizesGood, pilgrimage, undergoingHealing, apparentEnd, show ¬ t < depth by omega]

/-- One population can have a free future for each member and no common deadline. -/
theorem universal_without_uniform_deadline :
    (∀ d, FreelyReconciled (pilgrimage 1 d) byConsent) ∧
    ¬ ∃ t, ∀ d, FreeCommunionAt (pilgrimage 1 d) byConsent t := by
  refine ⟨universal_free_reconciliation _ (pilgrimage_background 1) (pilgrimage_hinge 1)
    reception_by_consent.1 reception_by_consent.2, ?_⟩
  rintro ⟨t, all⟩
  obtain ⟨_, _, _, _, schedule⟩ := pilgrimage_witness 1 t
  have bound := (schedule t).1 (all t)
  omega

/-- Inside the universalist family itself, two wills can share their entire history
of illumination and every previous answer. Either answer is possible on this lucid
occasion, and both histories reach free communion under the same reception policy. -/
theorem free_alternatives_in_full_light (d : ℕ) :
    let now := pilgrimage 1 d
    let later := pilgrimage 1 (d + 1)
    now.obstruction = later.obstruction ∧ now.illumination = later.illumination ∧
    now.appearsUltimate = later.appearsUltimate ∧ now.rationalAim = later.rationalAim ∧
    (∀ t < d + 1, now.answer t = later.answer t) ∧ Lucid now (d + 1) ∧ Lucid later (d + 1) ∧
    FreeCommunionAt now byConsent (d + 1) ∧ later.answer (d + 1) = .withhold ∧
    FreelyReconciled now byConsent ∧ FreelyReconciled later byConsent := by
  obtain ⟨_, _, _, seesNow, schedule⟩ := pilgrimage_witness 1 d
  obtain ⟨_, _, _, seesLater, _⟩ := pilgrimage_witness 1 (d + 1)
  refine ⟨rfl, rfl, rfl, rfl, ?_, seesNow _ (by omega), seesLater _ (by omega),
    (schedule _).2 (by omega), ?_, universal_without_uniform_deadline.1 _,
    universal_without_uniform_deadline.1 _⟩
  · intro t ht
    simp [pilgrimage_answer, show ¬ 1 + d ≤ t by omega, show ¬ 1 + (d + 1) ≤ t by omega]
  · simp [pilgrimage_answer]

/-! ## Two distinct ways the argument can stop -/

/-- A genuinely repeated offer can meet the same unresolved misconception each time.
The prohibition of final refusal in full light has no purchase until sight is healed. -/
theorem repeated_grace_without_purification :
    ∃ w, TeleologicalAttraction w ∧ UnendingTruthfulGrace w ∧ (∀ t, w.illumination t) ∧
      NoClearEyedFinalChoiceOfEvil w ∧ FidelityOfLucidAssent w ∧ ¬ RestorativeJudgment w ∧
      (∀ t, w.obstruction t = 1) ∧ ¬ FreelyReconciled w byConsent := by
  let w : FiniteRationalWill := ⟨fun _ => 1, fun _ => True, fun _ e => e = .substitute,
    fun _ => .substitute, fun _ => .withhold⟩
  have dark (t : ℕ) : ¬ Lucid w t := by simp [w, Lucid]
  refine ⟨w, fun _ => rfl, ⟨fun s => ⟨s, le_rfl, trivial⟩, ?_⟩, fun _ => trivial,
    fun s h => (dark s (h s le_rfl)).elim, fun s h => (dark s (h s le_rfl)).elim,
    ?_, fun _ => rfl, ?_⟩
  · intro t
    simp [w]
  · intro judgment
    exact (Nat.lt_irrefl 1) (judgment.purifies 0 trivial (by decide))
  · rintro ⟨s, joined⟩
    exact Answer.noConfusion (joined s le_rfl).1.1

/-- If lucid consent is reversible, the hinge secures fresh free assents after
every date, while permanent communion need never begin. -/
theorem recurrent_assent_without_fidelity :
    ∃ w, TeleologicalAttraction w ∧ UnendingTruthfulGrace w ∧ RestorativeJudgment w ∧
      NoClearEyedFinalChoiceOfEvil w ∧ (∀ s, ∃ t ≥ s, FreeCommunionAt w byConsent t) ∧
      ¬ FidelityOfLucidAssent w ∧ ¬ FreelyReconciled w byConsent := by
  let w := undergoingHealing 0 (fun t => if t % 2 = 0 then .consent else .withhold)
  have light := eventually_lucid (w := w) (healing_attraction _ _) (healing_grace _ _)
    (healing_judgment _ _)
  have hinge : NoClearEyedFinalChoiceOfEvil w := by
    intro s _ refuses
    have h := refuses (2 * s) (by omega)
    simp [w, undergoingHealing] at h
  have unstable : ¬ FreelyReconciled w byConsent := by
    rintro ⟨s, joined⟩
    have yes := (joined (2 * s + 1) (by omega)).1.1
    simp [w, undergoingHealing, show (2 * s + 1) % 2 = 1 by omega] at yes
  refine ⟨w, healing_attraction _ _, healing_grace _ _, healing_judgment _ _, hinge, ?_,
    fun stable => unstable ((freelyReconciled_iff_noClearEyedFinalChoice light stable
      reception_by_consent.1 reception_by_consent.2).2 hinge), unstable⟩
  intro s
  obtain ⟨t, ht, _, joined⟩ := free_assent_after light hinge reception_by_consent.1
    reception_by_consent.2 s
  exact ⟨t, ht, joined⟩

/-- Alternating lucid answers satisfy the hinge, but no recurring review of a fixed
finite stock can account for their delays. Such a stock eventually stays empty. -/
theorem hinge_without_grounded_review : ∃ w, NoClearEyedFinalChoiceOfEvil w ∧
    ¬ ∃ plan : ReviewPlan, plan.Recurring ∧ DelayRequiresGround w plan := by
  obtain ⟨w, aim, grace, judgment, hinge, _, _, unstable⟩ := recurrent_assent_without_fidelity
  refine ⟨w, hinge, ?_⟩
  rintro ⟨plan, recurs, grounded⟩
  obtain ⟨s, sight⟩ := eventually_lucid aim grace judgment
  obtain ⟨r, resolved⟩ := ReviewPlan.eventually_resolved recurs
  apply unstable
  refine ⟨max s r, fun t ht => ?_⟩
  have clear := sight t ((le_max_left s r).trans ht)
  have empty := resolved t ((le_max_right s r).trans ht)
  apply (freeCommunionAt_iff_recognized_consent reception_by_consent.1 reception_by_consent.2 t).2
  refine ⟨?_, clear.2⟩
  cases answer : w.answer t with
  | consent => rfl
  | withhold => exact (grounded t clear answer empty).elim

/-! ## Perpetual withholding and the power to bind future choices

A refusal now concerns one answer. Perpetual withholding concerns every answer
on one history. Irrevocability concerns every admissible continuation of a finite
history. Both perpetual postponement and self-sealing defeat guaranteed assent.
Only self-sealing requires a choice that binds later agency. -/

inductive Stance
  | deliberating | joined | sealed
  deriving DecidableEq

/-- While deliberating all three moves are open. A self-binding choice closes the
future in either direction. Every continuation must respect the choice made. -/
def Permitted (before after : Stance) : Prop := before = .deliberating ∨ after = before

def Admissible (path : ℕ → Stance) : Prop :=
  path 0 = .deliberating ∧ ∀ t, Permitted (path t) (path (t + 1))

def decision (chosen : Stance) : ℕ → Stance
  | 0 => .deliberating
  | _ + 1 => chosen

theorem decision_admissible (chosen : Stance) : Admissible (decision chosen) := by
  refine ⟨rfl, fun t => ?_⟩
  cases t with
  | zero => exact Or.inl rfl
  | succ t => exact Or.inr rfl

theorem commitment_binds_every_continuation {path : ℕ → Stance} (legal : Admissible path)
    {s : ℕ} {stance : Stance} (binding : stance ≠ .deliberating) (chosen : path s = stance) :
    ∀ t ≥ s, path t = stance := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact chosen
  | succ n _ ih =>
    rcases legal.2 n with openAt | holds
    · exact (binding (ih.symm.trans openAt)).elim
    · exact holds.trans ih

def libertarianLife (path : ℕ → Stance) : FiniteRationalWill :=
  undergoingHealing 0 (fun t => if path t = .joined then .consent else .withhold)

/-- A continuation preserves the whole stance history through the given date,
including whether the creature has already made a binding choice. -/
def ContinuesThrough (path next : ℕ → Stance) (k : ℕ) : Prop :=
  Admissible next ∧ ∀ t ≤ k, next t = path t

def WithholdsFrom (path : ℕ → Stance) (k : ℕ) : Prop :=
  ∀ t ≥ k, (libertarianLife path).answer t = .withhold

def RefusalBinds (path : ℕ → Stance) (k : ℕ) : Prop :=
  Admissible path ∧ ∀ next, ContinuesThrough path next k → WithholdsFrom next k

theorem sealing_binds_refusal {path : ℕ → Stance} (actual : Admissible path) {k : ℕ}
    (sealedAt : path k = .sealed) : RefusalBinds path k := by
  refine ⟨actual, ?_⟩
  intro next ⟨legal, agrees⟩ t ht
  have locked := commitment_binds_every_continuation legal (by decide : Stance.sealed ≠ .deliberating)
    ((agrees k le_rfl).trans sealedAt) t ht
  simp [libertarianLife, undergoingHealing, locked]

theorem libertarian_background {path : ℕ → Stance} (legal : Admissible path) :
    Background (libertarianLife path) := by
  refine ⟨healing_attraction _ _, healing_grace _ _, healing_judgment _ _, ?_⟩
  intro s _ yes t ht
  simp [libertarianLife, undergoingHealing] at yes ⊢
  exact commitment_binds_every_continuation legal (by decide : Stance.joined ≠ .deliberating) yes t ht

/-- On a sealed branch, granting communion at any later occasion would receive an
actual withholding of assent. Such a grant witnesses the precise policy violation. -/
theorem receiving_the_sealed_overrides {path : ℕ → Stance} (legal : Admissible path)
    {s : ℕ} (sealedAt : path s = .sealed) {t : ℕ} (ht : s ≤ t)
    (received : p t ((libertarianLife path).answer t)) : p t .withhold ∧ ¬ NonCoercion p := by
  have locked := commitment_binds_every_continuation legal
    (by decide : Stance.sealed ≠ .deliberating) sealedAt t ht
  have forced : p t .withhold := by simpa [libertarianLife, undergoingHealing, locked] using received
  exact ⟨forced, fun h => h t forced⟩

/-- Two admissible histories share their initial state and the same unobstructed
intellectual life. One freely joins, the other freely and irrevocably seals itself. -/
theorem libertarian_countermodel :
    ∃ accept sealedPath : ℕ → Stance, Admissible accept ∧ Admissible sealedPath ∧ accept 0 = sealedPath 0 ∧
      accept 1 = .joined ∧ sealedPath 1 = .sealed ∧
      Background (libertarianLife accept) ∧ Background (libertarianLife sealedPath) ∧
      (∀ t, Lucid (libertarianLife sealedPath) t) ∧
      FreelyReconciled (libertarianLife accept) byConsent ∧
      ¬ NoClearEyedFinalChoiceOfEvil (libertarianLife sealedPath) ∧
      (∀ p : Reception, ¬ FreelyReconciled (libertarianLife sealedPath) p) := by
  have sight (t : ℕ) : Lucid (libertarianLife (decision .sealed)) t := by
    simp [Lucid, RecognizesGood, libertarianLife, undergoingHealing, apparentEnd]
  have refuses (t : ℕ) : (libertarianLife (decision .sealed)).answer t = .withhold := by
    cases t <;> rfl
  refine ⟨decision .joined, decision .sealed, decision_admissible _, decision_admissible _,
    rfl, rfl, rfl, libertarian_background (decision_admissible _),
    libertarian_background (decision_admissible _), sight, ⟨1, ?_⟩,
    fun h => h 0 (fun t _ => sight t) (fun t _ => refuses t), ?_⟩
  · intro t ht
    cases t with
    | zero => omega
    | succ n => exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, reception_by_consent.2 _⟩
  · rintro p ⟨s, future⟩
    have yes := (future s le_rfl).1.1
    rw [refuses] at yes
    contradiction

def alwaysDeliberating : ℕ → Stance := fun _ => .deliberating

/-- After any finite prefix of the open path, the creature can join at the very
next occasion and freely remain in communion thereafter. -/
theorem always_deliberating_has_joining_continuation (k : ℕ) :
    ∃ next, ContinuesThrough alwaysDeliberating next k ∧ next (k + 1) = .joined ∧
      ∀ t > k, FreeCommunionAt (libertarianLife next) byConsent t := by
  let next := fun t => if t ≤ k then Stance.deliberating else .joined
  have legal : Admissible next := by
    refine ⟨by simp [next], fun t => ?_⟩
    by_cases early : t ≤ k
    · exact Or.inl (by simp [next, early])
    · exact Or.inr (by simp [next, early, show ¬ t + 1 ≤ k by omega])
  refine ⟨next, ⟨legal, fun t ht => by simp [next, ht, alwaysDeliberating]⟩, by simp [next], ?_⟩
  intro t ht
  have joined : next t = .joined := by simp [next, Nat.not_le_of_gt ht]
  have yes : (libertarianLife next).answer t = .consent := by
    simp [libertarianLife, undergoingHealing, joined]
  exact ⟨⟨yes, yes⟩, ⟨rfl, rfl⟩, reception_by_consent.2 _⟩

theorem open_refusal_never_binds (k : ℕ) : ¬ RefusalBinds alwaysDeliberating k := by
  rintro ⟨_, binds⟩
  obtain ⟨next, continues, _, joined⟩ := always_deliberating_has_joining_continuation k
  have no := binds next continues (k + 1) (Nat.le_succ _)
  exact Answer.noConfusion (no.symm.trans (joined (k + 1) (Nat.lt_succ_self _)).1.1)

/-- Every actual answer is a lucid withholding, yet every finite history leaves
assent open. The common background thus permits loss through repeated delay alone. -/
theorem always_deliberating_countermodel :
    Admissible alwaysDeliberating ∧ Background (libertarianLife alwaysDeliberating) ∧
      (∀ t, Lucid (libertarianLife alwaysDeliberating) t) ∧ WithholdsFrom alwaysDeliberating 0 ∧
      ¬ NoClearEyedFinalChoiceOfEvil (libertarianLife alwaysDeliberating) ∧
      (∀ p, ¬ FreelyReconciled (libertarianLife alwaysDeliberating) p) ∧
      ∀ k, ¬ RefusalBinds alwaysDeliberating k := by
  have legal : Admissible alwaysDeliberating := ⟨rfl, fun _ => Or.inl rfl⟩
  have sight (t : ℕ) : Lucid (libertarianLife alwaysDeliberating) t := by
    simp [Lucid, RecognizesGood, libertarianLife, undergoingHealing, apparentEnd]
  have holds : WithholdsFrom alwaysDeliberating 0 := fun _ _ => rfl
  refine ⟨legal, libertarian_background legal, sight, holds,
    fun hinge => hinge 0 (fun t _ => sight t) holds, ?_, open_refusal_never_binds⟩
  rintro p ⟨s, tail⟩
  exact Answer.noConfusion ((holds s (Nat.zero_le s)).symm.trans (tail s le_rfl).1.1)

/-- The projection records identical actual wills for the two histories. Their
different powers of future choice can be read from their admissible continuations. -/
theorem same_actual_will_different_continuations :
    libertarianLife alwaysDeliberating = libertarianLife (decision .sealed) ∧
      ¬ RefusalBinds alwaysDeliberating 1 ∧ RefusalBinds (decision .sealed) 1 := by
  refine ⟨?_, open_refusal_never_binds 1, sealing_binds_refusal (decision_admissible _) rfl⟩
  unfold libertarianLife
  congr 1
  funext t
  cases t <;> rfl

/-! ## The scope of the conclusion -/

inductive Creature
  | human (id : ℕ) | adversary

def HumanReconciliation (life : Creature → FiniteRationalWill) (p : Reception) : Prop :=
  ∀ n, FreelyReconciled (life (.human n)) p

/-- Given the human conclusion and the same background for the adversary, extending
the conclusion to everyone is equivalent to extending the volitional hinge to it. -/
theorem scope_iff_adversary_hinge {life : Creature → FiniteRationalWill}
    (human : HumanReconciliation life p) (adversary : Background (life .adversary))
    (welcome : WelcomesConsent p) (free : NonCoercion p) :
    (∀ c, FreelyReconciled (life c) p) ↔ NoClearEyedFinalChoiceOfEvil (life .adversary) := by
  have exactHinge := freelyReconciled_iff_noClearEyedFinalChoice
    (eventually_lucid adversary.attraction adversary.grace adversary.judgment)
    adversary.fidelity welcome free
  exact ⟨fun all => exactHinge.1 (all .adversary), fun h c => by
    cases c with
    | human n => exact human n
    | adversary => exact exactHinge.2 h⟩

private def worldWith (other : FiniteRationalWill) : Creature → FiniteRationalWill
  | .human n => pilgrimage 1 n
  | .adversary => other

/-- Every human's complete history agrees across the two worlds. Both adversaries
also satisfy the common background, yet their destinies differ. -/
theorem human_scope_independent :
    ∃ a b : Creature → FiniteRationalWill,
      (∀ n, a (.human n) = b (.human n)) ∧
      HumanReconciliation a byConsent ∧ HumanReconciliation b byConsent ∧
      Background (a .adversary) ∧ Background (b .adversary) ∧
      FreelyReconciled (a .adversary) byConsent ∧ ¬ FreelyReconciled (b .adversary) byConsent := by
  obtain ⟨join, sealedPath, _, _, _, _, _, bj, bs, _, joined, _, closed⟩ := libertarian_countermodel
  exact ⟨worldWith (libertarianLife join), worldWith (libertarianLife sealedPath), fun _ => rfl,
    universal_without_uniform_deadline.1, universal_without_uniform_deadline.1, bj, bs,
    joined, closed byConsent⟩

end DDF.Rivals.UniversalReconciliationSteelman
