import Mathlib.Order.Interval.Finset.Nat

/-!
# Conditional immortality and terminal cessation

Each name denotes the same created bearer throughout a history, including times
at which that bearer no longer lives. A case records desert and what is owed to
each injured neighbor. A separate docket records what was found and delivered.
One unit of desert warrants one time unit of experienced sanction in this model.
A separate standard specifies which cases warrant terminal destruction as punishment.
The course of a life and its judicial assessment can therefore be compared.
-/

namespace DDF.Rivals.ConditionalImmortalitySteelman

variable {P : Type*}

structure Account (P : Type*) where
  desert : ℕ
  injury : P → ℕ

abbrev Facts (P : Type*) := P → Account P

structure Docket (P : Type*) where
  verdictAt : P → ℕ
  verdict : P → Account P
  deliveryAt : P → P → ℕ
  delivered : P → P → ℕ

/-- A public finding and effective, individually addressed remedies at the hearing. -/
def fairDocket (f : Facts P) : Docket P where
  verdictAt := fun _ => 1
  verdict := f
  deliveryAt := fun _ _ => 1
  delivered := fun p v => (f p).injury v

inductive Reply where | accept | refuse
  deriving DecidableEq

/-- Initial and decisive replies belong to the bearer. Either may differ from the other. -/
structure Choice where
  initial : Reply
  decisive : Reply
  deriving DecidableEq

abbrev History (P : Type*) := P → Choice

inductive Fate where | communion | ceased | punitiveExile | peacefulExile
  deriving DecidableEq

inductive Stage where | hearing | sentence | settled (fate : Fate)
  deriving DecidableEq

abbrev Rule := Reply → Fate

def conditional : Rule
  | .accept => .communion
  | .refuse => .ceased

def endlessExile : Rule
  | .accept => .communion
  | .refuse => .punitiveExile

def peacefulExile : Rule
  | .accept => .communion
  | .refuse => .peacefulExile

/-- Everyone receives the same hearing interval, including a bearer with zero desert. -/
def cutoff (f : Facts P) (p : P) := (f p).desert + 2

def stage (f : Facts P) (k : Rule) (w : History P) (p : P) (t : ℕ) : Stage :=
  if t < 2 then .hearing
  else if t < cutoff f p then .sentence else .settled (k (w p).decisive)

theorem settled_from (f : Facts P) (k : Rule) (w : History P) (p : P) {t : ℕ}
    (ht : cutoff f p ≤ t) : stage f k w p t = .settled (k (w p).decisive) := by
  have htwo : ¬ t < 2 := by unfold cutoff at ht; omega
  simp [stage, htwo, Nat.not_lt.mpr ht]

def Alive (s : Stage) : Prop := s ≠ .settled .ceased
def Communion (s : Stage) : Prop := s = .settled .communion
/-- Occupied times of conscious punishment. The terminal loss has its own judicial assessment. -/
def ExperiencesSanction (s : Stage) : Prop := s = .sentence ∨ s = .settled .punitiveExile

/-- A remedy reaches this very victim while alive. A ledger credit after death
    cannot count as a delivered good. -/
structure MadeWholeBy (f : Facts P) (j : Docket P) (k : Rule) (w : History P)
    (p v : P) (t : ℕ) : Prop where
  onTime : j.deliveryAt p v ≤ t
  amount : j.delivered p v = (f p).injury v
  recipientAlive : Alive (stage f k w v (j.deliveryAt p v))

def JusticeCompleteBy (f : Facts P) (j : Docket P) (k : Rule) (w : History P)
    (p : P) (t : ℕ) : Prop :=
  (j.verdictAt p ≤ t ∧ j.verdict p = f p) ∧
    ∀ v, 0 < (f p).injury v → MadeWholeBy f j k w p v t

theorem justice_persists {f : Facts P} {j : Docket P} {k : Rule} {w : History P}
    {p : P} {s t : ℕ} (h : JusticeCompleteBy f j k w p s) (hst : s ≤ t) :
    JusticeCompleteBy f j k w p t := by
  refine ⟨⟨h.1.1.trans hst, h.1.2⟩, ?_⟩
  intro v hv
  have paid := h.2 v hv
  exact { paid with onTime := paid.onTime.trans hst }

theorem fair_delivery (f : Facts P) (k : Rule) (w : History P) (p v : P) {t : ℕ}
    (ht : 1 ≤ t) : MadeWholeBy f (fairDocket f) k w p v t :=
  ⟨ht, rfl, by simp [Alive, stage, fairDocket]⟩

theorem fair_hearing (f : Facts P) (k : Rule) (w : History P) (p : P) :
    JusticeCompleteBy f (fairDocket f) k w p 1 :=
  ⟨⟨le_rfl, rfl⟩, fun v _ => fair_delivery f k w p v le_rfl⟩

def EventuallyAlways (Q : ℕ → Prop) : Prop := ∃ start, ∀ t ≥ start, Q t

theorem stable_fate_iff (f : Facts P) (k : Rule) (w : History P) (p : P) (Q : Stage → Prop) :
    EventuallyAlways (fun t => Q (stage f k w p t)) ↔ Q (.settled (k (w p).decisive)) := by
  constructor
  · rintro ⟨n, h⟩
    have obs : Q (stage f k w p (max n (cutoff f p))) := h _ (le_max_left ..)
    rwa [settled_from f k w p (le_max_right ..)] at obs
  · intro h
    refine ⟨cutoff f p, fun t ht => ?_⟩
    exact (congrArg Q (settled_from f k w p ht)).mpr h

/-- A divine grant is a separate input from a creature's experienced state. -/
abbrev Grant := Reply → Bool

def conditionalGrant : Grant
  | .accept => true
  | .refuse => false

def Sustained (f : Facts P) (g : Grant) (w : History P) (p : P) (t : ℕ) : Prop :=
  t < cutoff f p ∨ g (w p).decisive = true

def LifeRequiresSustenance (f : Facts P) (k : Rule) (g : Grant) (w : History P) : Prop :=
  ∀ p t, Alive (stage f k w p t) → Sustained f g w p t

theorem conditional_gift_iff_alive (f : Facts P) (w : History P) (p : P) (t : ℕ) :
    Sustained f conditionalGrant w p t ↔ Alive (stage f conditional w p t) := by
  by_cases ht : t < cutoff f p
  · simp [Sustained, ht, stage, Alive]
    split <;> simp
  · rw [settled_from _ _ _ _ (Nat.le_of_not_lt ht)]
    cases h : (w p).decisive <;> simp [Sustained, ht, h, conditionalGrant, Alive, conditional]

theorem contingent_life (f : Facts P) (w : History P) :
    LifeRequiresSustenance f conditional conditionalGrant w :=
  fun p t => (conditional_gift_iff_alive f w p t).2

/-- Measure the experienced sanction by counting all and only its occupied times. -/
def FiniteSentence (f : Facts P) (k : Rule) (w : History P) (p : P) : Prop :=
  ∃ days : Finset ℕ, (∀ t, t ∈ days ↔ ExperiencesSanction (stage f k w p t)) ∧
    days.card = (f p).desert

def sentenceDays (f : Facts P) (p : P) := Finset.Ico 2 (cutoff f p)

theorem sentence_days_without_punitive_exile (f : Facts P) (k : Rule)
    (hk : ∀ r, k r ≠ .punitiveExile) (w : History P) (p : P) (t : ℕ) :
    t ∈ sentenceDays f p ↔ ExperiencesSanction (stage f k w p t) := by
  by_cases h : t < 2
  · simp [sentenceDays, Finset.mem_Ico, stage, h, Nat.not_le.mpr h, ExperiencesSanction]
  · by_cases ht : t < cutoff f p <;>
      simp [sentenceDays, Finset.mem_Ico, stage, h, Nat.le_of_not_lt h, ht, ExperiencesSanction, hk]

theorem conditional_sentence_days (f : Facts P) (w : History P) (p : P) (t : ℕ) :
    t ∈ sentenceDays f p ↔ ExperiencesSanction (stage f conditional w p t) :=
  sentence_days_without_punitive_exile f conditional (by intro r; cases r <;> decide) w p t

theorem sentence_card (f : Facts P) (p : P) : (sentenceDays f p).card = (f p).desert := by
  simp [sentenceDays, cutoff]

theorem experienced_sentence_proportionality (f : Facts P) (w : History P) (p : P) :
    FiniteSentence f conditional w p :=
  ⟨sentenceDays f p, conditional_sentence_days f w p, sentence_card f p⟩

theorem comparative_proportionality (f : Facts P) (p q : P) :
    (sentenceDays f p).card < (sentenceDays f q).card ↔ (f p).desert < (f q).desert := by
  rw [sentence_card, sentence_card]

/-! ## Agency at a common decision point -/

def CommunionRequiresAssent (f : Facts P) (k : Rule) : Prop :=
  ∀ (w : History P) p t, Communion (stage f k w p t) → (w p).decisive = .accept

/-- Communion requires consent, and a bearer who gives it actually enters communion. -/
def NoCoercedLove (f : Facts P) (k : Rule) : Prop :=
  CommunionRequiresAssent f k ∧ ∀ (w : History P) p, (w p).decisive = .accept →
    Communion (stage f k w p (cutoff f p))

theorem conditional_requires_assent (f : Facts P) : CommunionRequiresAssent f conditional := by
  intro w p t hc
  cases h : (w p).decisive with
  | accept => rfl
  | refuse =>
    simp only [Communion, stage, h, conditional] at hc
    split at hc <;> first | contradiction | split at hc <;> contradiction

theorem conditional_love_is_free (f : Facts P) : NoCoercedLove f conditional := by
  refine ⟨conditional_requires_assent f, fun w p ha => ?_⟩
  rw [settled_from f conditional w p le_rfl, ha]
  rfl

/-- Fix every other person's entire choice and the focal bearer's earlier reply and stages. -/
def SamePast (f : Facts P) (k : Rule) (w w' : History P) (p : P) : Prop :=
  (∀ q, q ≠ p → w' q = w q) ∧ (w' p).initial = (w p).initial ∧
    ∀ t < cutoff f p, stage f k w' p t = stage f k w p t

/-- Compare both choices at the decision. Persistence requires a fact about later stages. -/
def RealRefusalPossible (f : Facts P) (k : Rule) : Prop :=
  ∀ (w : History P) p, ∃ yes no : History P,
    SamePast f k w yes p ∧ SamePast f k w no p ∧
    (yes p).decisive = .accept ∧ (no p).decisive = .refuse ∧
    Communion (stage f k yes p (cutoff f p)) ∧
    ¬ Communion (stage f k no p (cutoff f p))

private theorem change_decision (f : Facts P) (k : Rule) (w : History P) (p : P) (r : Reply) :
    ∃ w' : History P, SamePast f k w w' p ∧ (w' p).decisive = r := by
  classical
  let w' := Function.update w p { w p with decisive := r }
  refine ⟨w', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    simp [w', Function.update_of_ne hq]
  · simp [w']
  · intro t ht
    simp [stage, ht]
  · simp [w']

theorem free_final_alternatives (f : Facts P) : RealRefusalPossible f conditional := by
  intro w p
  obtain ⟨yes, hy, ha⟩ := change_decision f conditional w p .accept
  obtain ⟨no, hn, hr⟩ := change_decision f conditional w p .refuse
  refine ⟨yes, no, hy, hn, ha, hr, (conditional_love_is_free f).2 yes p ha, ?_⟩
  intro home
  have assent := conditional_requires_assent f no p _ home
  simp [hr] at assent

/-! ## A common future free of active harm and experienced suffering -/

/-- An injurious course of conduct is still active in the opening interval.
    Judgment restrains it. A refusal is not itself counted as an injury. -/
def ActiveEvil (f : Facts P) (k : Rule) (w : History P) (p : P) (t : ℕ) : Prop :=
  stage f k w p t = .hearing ∧ ∃ v, 0 < (f p).injury v

/-- A living victim bears distress from any still outstanding injury, independently
    of what happens to its author. Delivered units stand for effective repair. -/
def Suffering (f : Facts P) (j : Docket P) (k : Rule) (w : History P) (v : P) (t : ℕ) : Prop :=
  ExperiencesSanction (stage f k w v t) ∨
    (Alive (stage f k w v t) ∧ ∃ p, 0 < (f p).injury v ∧ ¬ MadeWholeBy f j k w p v t)

def GlobalPeace (f : Facts P) (j : Docket P) (k : Rule) (w : History P) : Prop :=
  EventuallyAlways (fun t => ∀ p, ¬ ActiveEvil f k w p t ∧ ¬ Suffering f j k w p t)

def BoundedDesert (f : Facts P) : Prop := ∃ bound, ∀ p, (f p).desert ≤ bound

private theorem peace_at_settlement (f : Facts P) (j : Docket P) (k : Rule) (w : History P)
    (p : P) {t : ℕ} (ht : cutoff f p ≤ t) (hk : k (w p).decisive ≠ .punitiveExile)
    (paid : Alive (stage f k w p t) → ∀ q, 0 < (f q).injury p → MadeWholeBy f j k w q p t) :
    ¬ ActiveEvil f k w p t ∧ ¬ Suffering f j k w p t := by
  have hs := settled_from f k w p ht
  refine ⟨by simp [ActiveEvil, hs], ?_⟩
  rintro (penalty | ⟨alive, q, injury, unpaid⟩)
  · simp [ExperiencesSanction, hs, hk] at penalty
  · exact unpaid (paid alive q injury)

theorem peace_after_bound (f : Facts P) (k : Rule) (hk : ∀ r, k r ≠ .punitiveExile)
    (w : History P) {bound : ℕ} (hb : ∀ p, (f p).desert ≤ bound)
    {t : ℕ} (ht : bound + 2 ≤ t) (p : P) :
    ¬ ActiveEvil f k w p t ∧ ¬ Suffering f (fairDocket f) k w p t :=
  peace_at_settlement f (fairDocket f) k w p (Nat.le_trans (Nat.add_le_add_right (hb p) 2) ht)
    (hk _) (fun _ q _ => fair_delivery f k w q p (by omega))

/-- Individual finite sentences need a common bound for global elimination at a time. -/
theorem global_peace_iff_bounded (f : Facts P) (w : History P) :
    GlobalPeace f (fairDocket f) conditional w ↔ BoundedDesert f := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun p => ?_⟩
    by_contra! longer
    have hs : ExperiencesSanction (stage f conditional w p (n + 2)) :=
      (conditional_sentence_days ..).1 (Finset.mem_Ico.mpr ⟨by omega, by unfold cutoff; omega⟩)
    exact (hn (n + 2) (by omega) p).2 (.inl hs)
  · rintro ⟨b, hb⟩
    exact ⟨b + 2, fun _ ht p =>
      peace_after_bound f conditional (by intro r; cases r <;> decide) w hb ht p⟩

def NoPerpetualPointlessTorment (f : Facts P) (j : Docket P) (k : Rule) (g : Grant)
    (w : History P) : Prop :=
  ¬ ∃ p, EventuallyAlways (fun t => Sustained f g w p t ∧ Suffering f j k w p t)

/-- After settlement every continuing gift supports communion, even without a global bound. -/
theorem good_end_of_sustenance (f : Facts P) (w : History P) (p : P) {t : ℕ}
    (ht : cutoff f p ≤ t) (hg : Sustained f conditionalGrant w p t) :
    Communion (stage f conditional w p t) := by
  rw [settled_from _ _ _ _ ht]
  cases hc : (w p).decisive <;> simp_all [Sustained, Nat.not_lt.mpr ht, conditionalGrant,
    conditional, Communion]

theorem no_unending_torment (f : Facts P) (w : History P) :
    NoPerpetualPointlessTorment f (fairDocket f) conditional conditionalGrant w := by
  rintro ⟨p, n, h⟩
  let t := max n (cutoff f p)
  obtain ⟨hg, hs⟩ := h t (le_max_left ..)
  have home := good_end_of_sustenance f w p (le_max_right n (cutoff f p)) hg
  have htime : 1 ≤ t := by
    have hh : cutoff f p ≤ t := le_max_right ..
    unfold cutoff at hh
    omega
  rcases hs with hp | ⟨_, q, _, unpaid⟩
  · change stage f conditional w p t = .settled .communion at home
    simp [ExperiencesSanction, home] at hp
  · exact unpaid (fair_delivery _ _ _ _ _ htime)

/-! ## The missing bearer and the judicial boundary -/

def PermanentLoss (f : Facts P) (k : Rule) (w : History P) (p : P) : Prop :=
  Alive (stage f k w p 0) ∧ EventuallyAlways (fun t => ¬ Alive (stage f k w p t))

theorem permanent_loss_iff (f : Facts P) (w : History P) (p : P) :
    PermanentLoss f conditional w p ↔ (w p).decisive = .refuse := by
  unfold PermanentLoss
  rw [stable_fate_iff f conditional w p (fun s => ¬ Alive s)]
  cases h : (w p).decisive <;> simp [stage, conditional, Alive]

def UniversalRestoration (f : Facts P) (k : Rule) (w : History P) : Prop :=
  ∀ p, EventuallyAlways (fun t => Communion (stage f k w p t))

theorem restoration_iff_universal_assent (f : Facts P) (w : History P) :
    UniversalRestoration f conditional w ↔ ∀ p, (w p).decisive = .accept := by
  unfold UniversalRestoration
  apply forall_congr'
  intro p
  rw [stable_fate_iff]
  cases h : (w p).decisive <;> simp [Communion, conditional]

theorem actual_refusal_costs_restoration (f : Facts P) (w : History P) {p : P}
    (hr : (w p).decisive = .refuse) :
    PermanentLoss f conditional w p ∧ ¬ UniversalRestoration f conditional w := by
  refine ⟨(permanent_loss_iff ..).2 hr, fun ur => ?_⟩
  have ha := (restoration_iff_universal_assent ..).1 ur p
  simp [hr] at ha

/-- Every proposed finite cap is exceeded by some finite set of living times
    the same bearer would have had on the available assent branch. -/
theorem forfeited_future_exceeds_every_cap (f : Facts P) (w : History P) (p : P)
    (hr : (w p).decisive = .refuse) :
    ∃ yes : History P, SamePast f conditional w yes p ∧ (yes p).decisive = .accept ∧
      ∀ cap : ℕ, ∃ days : Finset ℕ, cap < days.card ∧
        ∀ t ∈ days, Communion (stage f conditional yes p t) ∧ ¬ Alive (stage f conditional w p t) := by
  obtain ⟨yes, same, ha⟩ := change_decision f conditional w p .accept
  refine ⟨yes, same, ha, fun cap => ⟨Finset.Ico (cutoff f p) (cutoff f p + cap + 1), ?_, ?_⟩⟩
  · rw [Nat.card_Ico]
    omega
  · intro t ht
    have after := (Finset.mem_Ico.mp ht).1
    rw [settled_from f conditional yes p after, settled_from f conditional w p after]
    simp [ha, hr, conditional, Communion, Alive]

/-- The refusal branch differs at the decision. Settlement then fixes its later fate. -/
theorem irrevocable_option_precludes_guaranteed_restoration
    (f : Facts P) (k : Rule) (freedom : RealRefusalPossible f k) (w : History P) (p : P) :
    ∃ alternative : History P, SamePast f k w alternative p ∧ ¬ UniversalRestoration f k alternative := by
  obtain ⟨_, no, _, same, _, _, _, excluded⟩ := freedom w p
  refine ⟨no, same, fun ur => ?_⟩
  apply excluded
  rw [settled_from f k no p le_rfl]
  exact (stable_fate_iff f k no p Communion).1 (ur p)

def CeasesAfter (f : Facts P) (k : Rule) (w : History P) (p : P) (t : ℕ) : Prop :=
  Alive (stage f k w p t) ∧ ¬ Alive (stage f k w p (t + 1))

private theorem alive_before_or_assents (f : Facts P) (w : History P) (p : P) (t : ℕ) :
    Alive (stage f conditional w p t) ↔ t < cutoff f p ∨ (w p).decisive = .accept := by
  rw [← conditional_gift_iff_alive]
  cases h : (w p).decisive <;> simp [Sustained, h, conditionalGrant]

theorem first_cessation_iff (f : Facts P) (w : History P) (p : P) (t : ℕ) :
    CeasesAfter f conditional w p t ↔ t = (f p).desert + 1 ∧ (w p).decisive = .refuse := by
  unfold CeasesAfter
  rw [alive_before_or_assents, alive_before_or_assents]
  cases h : (w p).decisive <;> simp [cutoff]
  omega

/-- A procedural criterion for an actual cessation. The transition depends on the life
    history, so a docket can fail this criterion even when cessation occurs on schedule. -/
def JudicialCessation (f : Facts P) (j : Docket P) (k : Rule) (w : History P) : Prop :=
  ∀ p t, CeasesAfter f k w p t → ∃ s ≤ t, JusticeCompleteBy f j k w p s

/-- Both safeguards must already hold while the person still lives. Facts, verdicts,
    awards and delivery times are independently variable inputs. -/
theorem judicial_cessation_iff (f : Facts P) (j : Docket P) (w : History P) :
    JudicialCessation f j conditional w ↔
      ∀ p, (w p).decisive = .refuse → JusticeCompleteBy f j conditional w p ((f p).desert + 1) := by
  constructor
  · intro safe p hr
    obtain ⟨_, earlier, doneBy⟩ := safe p _ ((first_cessation_iff ..).2 ⟨rfl, hr⟩)
    exact justice_persists doneBy earlier
  · intro ready p t terminal
    obtain ⟨rfl, hr⟩ := (first_cessation_iff ..).1 terminal
    exact ⟨_, le_rfl, ready p hr⟩

theorem fair_cessation (f : Facts P) (w : History P) :
    JudicialCessation f (fairDocket f) conditional w :=
  (judicial_cessation_iff ..).2 (fun p _ => justice_persists (fair_hearing f conditional w p) (by omega))

/-- A substantive judgment on terminal destruction as a penalty in its own right. -/
inductive TerminalJudgment where | spare | destruction
  deriving DecidableEq

abbrev TerminalStandard (P : Type*) := Account P → Reply → TerminalJudgment

/-- Assess each actual destruction against an independently specified standard on the facts. -/
def TerminalPenaltyWarranted (f : Facts P) (k : Rule) (w : History P)
    (standard : TerminalStandard P) : Prop :=
  ∀ p t, CeasesAfter f k w p t → standard (f p) (w p).decisive = .destruction

theorem terminal_penalty_warranted_iff (f : Facts P) (w : History P) (standard : TerminalStandard P) :
    TerminalPenaltyWarranted f conditional w standard ↔
      ∀ p, (w p).decisive = .refuse → standard (f p) .refuse = .destruction := by
  constructor
  · intro warranted p hr
    have h := warranted p _ ((first_cessation_iff ..).2 ⟨rfl, hr⟩)
    rwa [hr] at h
  · intro warrants p t death
    have hr := ((first_cessation_iff ..).1 death).2
    rw [hr]
    exact warrants p hr

/-- Two possible principles of desert. The first treats decisive refusal as sufficient.
    The second also requires positive culpability recorded in the case. -/
def refusalSuffices : TerminalStandard P := fun _ r =>
  if r = .refuse then .destruction else .spare

def culpableRefusal : TerminalStandard P := fun a r =>
  if r = .refuse ∧ 0 < a.desert then .destruction else .spare

/-! ## Continued life, consent and eternal conscious punishment -/

def EternalConsciousTorment (f : Facts P) (k : Rule) (w : History P) (p : P) : Prop :=
  EventuallyAlways (fun t => Alive (stage f k w p t) ∧ ExperiencesSanction (stage f k w p t))

def LivingExclusionIsPunitive (f : Facts P) (k : Rule) (w : History P) (p : P) : Prop :=
  ∀ t ≥ cutoff f p, Alive (stage f k w p t) → ¬ Communion (stage f k w p t) →
    ExperiencesSanction (stage f k w p t)

/-- For a free final refuser, endless conscious punishment needs continued life
    and a further principle about the character of living exclusion. -/
theorem ect_hinge (f : Facts P) (k : Rule) (g : Grant) (w : History P) (p : P)
    (consent : CommunionRequiresAssent f k) (hr : (w p).decisive = .refuse)
    (gift : ∀ t, Sustained f g w p t ↔ Alive (stage f k w p t)) :
    EternalConsciousTorment f k w p ↔
      EventuallyAlways (Sustained f g w p) ∧ LivingExclusionIsPunitive f k w p := by
  constructor
  · intro ect
    have tail := (stable_fate_iff f k w p (fun s => Alive s ∧ ExperiencesSanction s)).1 ect
    obtain ⟨n, hn⟩ := ect
    refine ⟨⟨n, fun t ht => (gift t).2 (hn t ht).1⟩, ?_⟩
    intro t ht _ _
    rw [settled_from f k w p ht]
    exact tail.2
  · rintro ⟨⟨n, supported⟩, penalty⟩
    refine ⟨max n (cutoff f p), fun t ht => ?_⟩
    have alive := (gift t).1 (supported t ((le_max_left ..).trans ht))
    refine ⟨alive, penalty t ((le_max_right ..).trans ht) alive (fun home => ?_)⟩
    have ha := consent w p t home
    simp [hr] at ha

theorem ect_excludes_finite_sentence (f : Facts P) (k : Rule) (w : History P) (p : P)
    (ect : EternalConsciousTorment f k w p) : ¬ FiniteSentence f k w p := by
  rintro ⟨days, measured, _⟩
  obtain ⟨n, hn⟩ := ect
  let t := max n (days.sup id + 1)
  have mem := (measured t).2 (hn t (le_max_left ..)).2
  have upper : t ≤ days.sup id := Finset.le_sup (f := id) mem
  have lower : days.sup id + 1 ≤ t := le_max_right ..
  omega

theorem conditional_excludes_ect (f : Facts P) (w : History P) (p : P) :
    ¬ EternalConsciousTorment f conditional w p :=
  fun ect => ect_excludes_finite_sentence f conditional w p ect (experienced_sentence_proportionality f w p)

/-! ## Inhabited histories and countermodels -/

/-- Two distinct bearers each injured the other. Their liabilities have different weights. -/
def twoCases : Facts Bool := fun p =>
  { desert := if p then 3 else 1
    injury := fun v => if p = v then 0 else if p then 3 else 1 }

def divided : History Bool := fun p =>
  ⟨.refuse, if p then .refuse else .accept⟩

def reconsidered : History Bool := fun _ => ⟨.refuse, .accept⟩

theorem initial_refusal_compatible_with_restoration :
    (∀ p, (reconsidered p).initial = .refuse) ∧ RealRefusalPossible twoCases conditional ∧
      NoCoercedLove twoCases conditional ∧
      UniversalRestoration twoCases conditional reconsidered :=
  ⟨fun _ => rfl, free_final_alternatives _, conditional_love_is_free _,
    (restoration_iff_universal_assent ..).2 (fun _ => rfl)⟩

theorem unconditional_cessation_fails_free_communion (f : Facts P) (p : P) :
    CommunionRequiresAssent f (fun _ => .ceased) ∧ ¬ NoCoercedLove f (fun _ => .ceased) ∧
      ¬ RealRefusalPossible f (fun _ => .ceased) := by
  have closed (w : History P) (q : P) (t : ℕ) : ¬ Communion (stage f (fun _ => .ceased) w q t) := by
    unfold Communion stage
    split
    · decide
    · split <;> simp
  let w : History P := fun _ => ⟨.accept, .accept⟩
  refine ⟨fun h q t home => (closed h q t home).elim, fun free => ?_, fun alternatives => ?_⟩
  · exact closed w p _ (free.2 w p rfl)
  · obtain ⟨yes, _, _, _, _, _, home, _⟩ := alternatives w p
    exact closed yes p _ home

structure Strengths (f : Facts P) (j : Docket P) (w : History P) (standard : TerminalStandard P) :
    Prop where
  contingent : LifeRequiresSustenance f conditional conditionalGrant w
  experiencedProportional : ∀ p, FiniteSentence f conditional w p
  alternatives : RealRefusalPossible f conditional
  unforced : NoCoercedLove f conditional
  peaceful : GlobalPeace f j conditional w
  noEndlessTorment : NoPerpetualPointlessTorment f j conditional conditionalGrant w
  continuingGift : ∀ p t, cutoff f p ≤ t → Sustained f conditionalGrant w p t →
    Communion (stage f conditional w p t)
  judicial : JudicialCessation f j conditional w
  victimsRepaired : ∀ p v, 0 < (f p).injury v → ∃ t, MadeWholeBy f j conditional w p v t
  terminalWarrant : TerminalPenaltyWarranted f conditional w standard

/-- A victim who will cease must receive each remedy before their own cutoff,
    whatever the debtor decides. -/
theorem Strengths.repair_precedes_victim_cessation
    {f : Facts P} {j : Docket P} {w : History P} {standard : TerminalStandard P}
    (h : Strengths f j w standard) {p v : P} (injured : 0 < (f p).injury v)
    (hr : (w v).decisive = .refuse) :
    j.deliveryAt p v < cutoff f v ∧ MadeWholeBy f j conditional w p v (j.deliveryAt p v) := by
  obtain ⟨_, paid⟩ := h.victimsRepaired p v injured
  refine ⟨?_, { paid with onTime := le_rfl }⟩
  exact ((alive_before_or_assents ..).1 paid.recipientAlive).resolve_right (by simp [hr])

theorem joint_strengths (f : Facts P) (w : History P) (hb : BoundedDesert f)
    (standard : TerminalStandard P)
    (warrants : ∀ p, (w p).decisive = .refuse → standard (f p) .refuse = .destruction) :
    Strengths f (fairDocket f) w standard where
  contingent := contingent_life f w
  experiencedProportional := experienced_sentence_proportionality f w
  alternatives := free_final_alternatives f
  unforced := conditional_love_is_free f
  peaceful := (global_peace_iff_bounded ..).2 hb
  noEndlessTorment := no_unending_torment f w
  continuingGift := fun p _ => good_end_of_sustenance f w p
  judicial := fair_cessation f w
  victimsRepaired := fun p v _ => ⟨1, fair_delivery f conditional w p v le_rfl⟩
  terminalWarrant := (terminal_penalty_warranted_iff f w standard).2 warrants

private theorem two_cases_bound (p : Bool) : (twoCases p).desert ≤ 3 := by cases p <;> decide

/-- Actual injury, distress, different sentences, one survivor and one lost bearer
    all occur in the very history satisfying the joint strengths. -/
theorem inhabited_steelman :
    Strengths twoCases (fairDocket twoCases) divided culpableRefusal ∧
    ActiveEvil twoCases conditional divided true 0 ∧
    Suffering twoCases (fairDocket twoCases) conditional divided false 0 ∧
    MadeWholeBy twoCases (fairDocket twoCases) conditional divided true false 1 ∧
    (sentenceDays twoCases false).card < (sentenceDays twoCases true).card ∧
    EventuallyAlways (fun t => Communion (stage twoCases conditional divided false t)) ∧
    PermanentLoss twoCases conditional divided true := by
  refine ⟨joint_strengths _ _ ⟨3, two_cases_bound⟩ culpableRefusal (by intro p _; cases p <;> decide),
    ⟨rfl, false, by decide⟩,
    .inr ⟨by simp [Alive, stage], true, by decide, ?_⟩, fair_delivery _ _ _ _ _ le_rfl,
    (comparative_proportionality ..).2 (by decide), (stable_fate_iff ..).2 rfl,
    (permanent_loss_iff ..).2 rfl⟩
  · exact fun paid => Nat.not_succ_le_zero 0 paid.onTime

/-- The same zero-desert history distinguishes two substantive readings of destruction.
    It contains no conscious sanction, and the bearer ceases at time two. -/
theorem zero_desert_refusal_distinguishes_terminal_standards :
    let f : Facts Unit := fun _ => ⟨0, fun _ => 0⟩
    let w : History Unit := fun _ => ⟨.refuse, .refuse⟩
    Strengths f (fairDocket f) w refusalSuffices ∧
      ¬ TerminalPenaltyWarranted f conditional w culpableRefusal ∧
      (∀ t, ¬ ExperiencesSanction (stage f conditional w () t)) ∧
      CeasesAfter f conditional w () 1 ∧ ∀ t ≥ 2, ¬ Alive (stage f conditional w () t) := by
  intro f w
  refine ⟨joint_strengths f w ⟨0, fun _ => le_rfl⟩ refusalSuffices (fun _ _ => rfl), ?_, ?_,
    (first_cessation_iff ..).2 ⟨rfl, rfl⟩, ?_⟩
  · intro warranted
    have h := (terminal_penalty_warranted_iff ..).1 warranted () rfl
    exact (by decide : culpableRefusal (f ()) .refuse ≠ .destruction) h
  · intro t penalty
    have mem := (conditional_sentence_days f w () t).2 penalty
    simp [sentenceDays, cutoff, f] at mem
  · intro t ht
    rw [settled_from f conditional w () ht]
    exact fun alive => alive rfl

/-- Here publication and all actual transfers happen on time, but the verdict
    understates the refuser's culpability while retaining the correct list of injuries. -/
def falseVerdict : Docket Bool :=
  { fairDocket twoCases with verdict := fun p => { twoCases p with desert := 0 } }

theorem full_redress_cannot_replace_truth :
    (∀ p v, MadeWholeBy twoCases falseVerdict conditional divided p v 1) ∧
    GlobalPeace twoCases falseVerdict conditional divided ∧
    CeasesAfter twoCases conditional divided true 4 ∧
    ¬ JudicialCessation twoCases falseVerdict conditional divided := by
  have receipt {p v : Bool} {t : ℕ}
      (h : MadeWholeBy twoCases (fairDocket twoCases) conditional divided p v t) :
      MadeWholeBy twoCases falseVerdict conditional divided p v t :=
    ⟨h.onTime, h.amount, h.recipientAlive⟩
  refine ⟨fun _ _ => receipt (fair_delivery _ _ _ _ _ le_rfl), ?_,
    (first_cessation_iff ..).2 ⟨rfl, rfl⟩, fun safe => ?_⟩
  · obtain ⟨n, peace⟩ := inhabited_steelman.1.peaceful
    refine ⟨n, fun t ht p => ⟨(peace t ht p).1, fun suffer => (peace t ht p).2 ?_⟩⟩
    rcases suffer with penalty | ⟨alive, q, injured, unpaid⟩
    · exact .inl penalty
    · exact .inr ⟨alive, q, injured, fun h => unpaid (receipt h)⟩
  · have ready := (judicial_cessation_iff ..).1 safe true rfl
    have wrong := congrArg Account.desert ready.1.2
    exact (by decide : (falseVerdict.verdict true).desert ≠ (twoCases true).desert) wrong

def lateRedress : Docket Bool :=
  { fairDocket twoCases with
    deliveryAt := fun p v => if p && !v then cutoff twoCases true else 1 }

theorem redress_at_cessation_is_too_late :
    lateRedress.verdict true = twoCases true ∧
    MadeWholeBy twoCases lateRedress conditional divided true false (cutoff twoCases true) ∧
    ¬ JudicialCessation twoCases lateRedress conditional divided := by
  refine ⟨rfl, ⟨le_rfl, rfl, (alive_before_or_assents ..).2 (.inr rfl)⟩, fun safe => ?_⟩
  have ready := (judicial_cessation_iff ..).1 safe true rfl
  exact (by decide : ¬ lateRedress.deliveryAt true false ≤ (twoCases true).desert + 1)
    (ready.2 false (by decide)).onTime

def unpaidVictim : Docket Bool :=
  { fairDocket twoCases with delivered := fun p v => if p && !v then 0 else (twoCases p).injury v }

theorem death_does_not_repair_a_victim :
    PermanentLoss twoCases conditional divided true ∧
    EventuallyAlways (fun t => Suffering twoCases unpaidVictim conditional divided false t) ∧
    ¬ GlobalPeace twoCases unpaidVictim conditional divided := by
  have distress (t : ℕ) : Suffering twoCases unpaidVictim conditional divided false t := by
    refine .inr ⟨(alive_before_or_assents ..).2 (.inr rfl), true, by decide, ?_⟩
    exact fun paid => (by decide : unpaidVictim.delivered true false ≠ (twoCases true).injury false) paid.amount
  refine ⟨(permanent_loss_iff ..).2 rfl, ⟨0, fun t _ => distress t⟩, ?_⟩
  rintro ⟨n, hn⟩
  exact (hn n le_rfl false).2 (distress n)

/-- The survivor withholds the unit owed to the refuser. All other entries stay as heard. -/
def unpaidCeasingVictim : Docket Bool :=
  { fairDocket twoCases with
    delivered := fun p v => if !p && v then 0 else (twoCases p).injury v }

theorem peace_can_conceal_an_unrepaired_victim :
    JudicialCessation twoCases unpaidCeasingVictim conditional divided ∧
    GlobalPeace twoCases unpaidCeasingVictim conditional divided ∧
    PermanentLoss twoCases conditional divided true ∧
    EventuallyAlways (fun t => Communion (stage twoCases conditional divided false t)) ∧
    (∀ t, ¬ MadeWholeBy twoCases unpaidCeasingVictim conditional divided false true t) ∧
    ∀ standard, ¬ Strengths twoCases unpaidCeasingVictim divided standard := by
  have unpaid (t : ℕ) : ¬ MadeWholeBy twoCases unpaidCeasingVictim conditional divided false true t :=
    fun h => (by decide : unpaidCeasingVictim.delivered false true ≠ (twoCases false).injury true) h.amount
  have receipt (p v : Bool) {t : ℕ} (ht : 1 ≤ t)
      (amount : unpaidCeasingVictim.delivered p v = (twoCases p).injury v) :
      MadeWholeBy twoCases unpaidCeasingVictim conditional divided p v t :=
    ⟨ht, amount, by simp [unpaidCeasingVictim, fairDocket, Alive, stage]⟩
  refine ⟨(judicial_cessation_iff ..).2 ?_, ⟨5, ?_⟩, (permanent_loss_iff ..).2 rfl,
    (stable_fate_iff ..).2 rfl, unpaid, ?_⟩
  · intro p hr
    cases p with
    | false => contradiction
    | true =>
      exact ⟨⟨by decide, rfl⟩, fun v _ => receipt true v (by decide) rfl⟩
  · intro t ht v
    have settled : cutoff twoCases v ≤ t := (Nat.add_le_add_right (two_cases_bound v) 2).trans ht
    apply peace_at_settlement _ _ _ _ _ settled (by cases v <;> decide)
    intro alive p _
    cases v with
    | false => exact receipt p false (by omega) (by cases p <;> rfl)
    | true => exact (alive (settled_from twoCases conditional divided true settled)).elim
  · intro standard strengths
    obtain ⟨t, paid⟩ := strengths.victimsRepaired false true (by decide)
    exact unpaid t paid

theorem perpetual_life_can_be_painful_or_peaceful :
    LifeRequiresSustenance twoCases endlessExile (fun _ => true) divided ∧
    EternalConsciousTorment twoCases endlessExile divided true ∧
    LifeRequiresSustenance twoCases peacefulExile (fun _ => true) divided ∧
    EventuallyAlways (fun t => Alive (stage twoCases peacefulExile divided true t) ∧
      ¬ Communion (stage twoCases peacefulExile divided true t) ∧
      ¬ ExperiencesSanction (stage twoCases peacefulExile divided true t)) ∧
    (∀ p, FiniteSentence twoCases peacefulExile divided p) ∧
    GlobalPeace twoCases (fairDocket twoCases) peacefulExile divided ∧
    ¬ EternalConsciousTorment twoCases peacefulExile divided true := by
  have quiet (r : Reply) : peacefulExile r ≠ .punitiveExile := by cases r <;> decide
  refine ⟨fun _ _ _ => .inr rfl, (stable_fate_iff twoCases endlessExile divided true
    (fun s => Alive s ∧ ExperiencesSanction s)).2 ?_, fun _ _ _ => .inr rfl,
    (stable_fate_iff twoCases peacefulExile divided true
      (fun s => Alive s ∧ ¬ Communion s ∧ ¬ ExperiencesSanction s)).2 ?_,
    fun p => ⟨sentenceDays twoCases p, sentence_days_without_punitive_exile _ _ quiet divided p,
      sentence_card _ p⟩,
    ⟨5, fun t ht p => peace_after_bound _ _ quiet divided two_cases_bound ht p⟩, fun ect => ?_⟩
  · exact ⟨by simp [Alive, divided, endlessExile], .inr rfl⟩
  · simp [Alive, Communion, ExperiencesSanction, divided, peacefulExile]
  · have h := (stable_fate_iff twoCases peacefulExile divided true
      (fun s => Alive s ∧ ExperiencesSanction s)).1 ect
    simp [Alive, ExperiencesSanction, peacefulExile, divided] at h

theorem unbounded_finite_sentences_can_overlap_forever :
    ∃ (f : Facts ℕ) (w : History ℕ), (∀ p, FiniteSentence f conditional w p) ∧
      NoPerpetualPointlessTorment f (fairDocket f) conditional conditionalGrant w ∧
      ¬ GlobalPeace f (fairDocket f) conditional w := by
  let f : Facts ℕ := fun n => ⟨n, fun _ => 0⟩
  let w : History ℕ := fun _ => ⟨.accept, .accept⟩
  refine ⟨f, w, experienced_sentence_proportionality f w, no_unending_torment f w, fun peace => ?_⟩
  obtain ⟨n, hn⟩ := (global_peace_iff_bounded ..).1 peace
  exact Nat.not_succ_le_self n (hn (n + 1))

end DDF.Rivals.ConditionalImmortalitySteelman
