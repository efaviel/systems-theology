import Mathlib.Data.ENat.Monoid

/-!
# Federal standing, satisfaction and unending judgment

Standing concerns a particular ancestral transgression. Time begins at execution
of sentence. Each punitive epoch collects one installment. The account records
the person's actual choices. The number of installments measures duration. A
separate degree of severity measures the intensity experienced at a punitive epoch.
-/

namespace DDF.Rivals.AugustinianReformedECT

variable {P : Type*}

structure Court (P : Type*) where
  head : P
  representedDescendant : P → Prop
  personallyParticipated : P → Prop
  guiltyOfOriginal : P → Prop

/-- The head's act grounds the descendant's original forensic standing.
Personal participation is a separate possible ground for the same verdict. -/
def FederalHeadship (c : Court P) : Prop :=
  ∀ p, c.guiltyOfOriginal p ↔ c.personallyParticipated p ∨
    (c.representedDescendant p ∧ c.personallyParticipated c.head)

def AccountabilityRequiresPersonalAgency (c : Court P) : Prop :=
  ∀ p, c.guiltyOfOriginal p → c.personallyParticipated p

theorem imputed_standing {c : Court P} (law : FederalHeadship c) {p : P}
    (member : c.representedDescendant p) (standing : c.guiltyOfOriginal c.head) :
    c.guiltyOfOriginal p := by
  obtain own | ⟨_, own⟩ := (law c.head).1 standing <;>
    exact (law p).2 (.inr ⟨member, own⟩)

/-- A realist who affirms genuine personal participation in the common act can
satisfy this agency test. Mere designation as a representative supplies no such fact. -/
theorem personal_agency_iff_participation {c : Court P} (law : FederalHeadship c) :
    AccountabilityRequiresPersonalAgency c ↔
      (c.personallyParticipated c.head → ∀ p, c.representedDescendant p →
        c.personallyParticipated p) := by
  constructor
  · exact fun agency head p member => agency p ((law p).2 (.inr ⟨member, head⟩))
  · intro participation p guilty
    obtain own | ⟨member, head⟩ := (law p).1 guilty
    · exact own
    · exact participation head p member

/-- The coefficient measures culpable affront. Dignity weights that coefficient. -/
def offenseGravity (affront : ℕ) (dignity : ℕ∞) : ℕ∞ := (affront : ℕ∞) * dignity

theorem gravity_at_infinite_dignity (affront : ℕ) :
    offenseGravity affront ⊤ = ⊤ ↔ 0 < affront := by
  cases affront with
  | zero => simp [offenseGravity]
  | succ k => simp [offenseGravity]

inductive Choice where
  | refrain
  | rebel (aggravation : ℕ)
  deriving DecidableEq

def Choice.charge : Choice → ℕ
  | .refrain => 0
  | .rebel k => k + 1

/-- The degree of aggravation above the ordinary offense. -/
def Choice.aggravation : Choice → ℕ
  | .refrain => 0
  | .rebel k => k

structure Account where
  original : ℕ∞
  choice : ℕ → Choice
  /-- Whether a sufficient substitutionary satisfaction is credited for this case. -/
  satisfied : Bool
  /-- The epoch at which the court closes this sentence by remission. Top leaves it open. -/
  remissionAt : ℕ∞ := ⊤
  /-- Culpable degree of the original affront, retained even at infinite dignity. -/
  originalAffront : ℕ := 1

def totalBefore (amount : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => totalBefore amount t + amount t

def Account.renewed (a : Account) := totalBefore (fun t => (a.choice t).charge)

def Account.accruedAggravation (a : Account) := totalBefore (fun t => (a.choice t).aggravation)

/-- Includes today's choice. Later choices cannot license an earlier installment. -/
def Account.assessed (a : Account) (t : ℕ) : ℕ∞ := a.original + (a.renewed (t + 1) : ℕ∞)

structure Life where
  punished : ℕ → Bool
  conscious : ℕ → Prop
  sustained : ℕ → Prop
  restored : ℕ → Prop
  severity : ℕ → ℕ

def Life.collected (l : Life) := totalBefore (fun t => (l.punished t).toNat)

def Warrant (a : Account) (t paid : ℕ) : Prop :=
  a.satisfied = false ∧ (paid : ℕ∞) < a.assessed t ∧ (t : ℕ∞) < a.remissionAt

theorem remission_extinguishes_warrants {a : Account} {r : ℕ}
    (event : a.remissionAt = r) {t : ℕ} (later : r ≤ t) (paid : ℕ) : ¬ Warrant a t paid :=
  fun h => (not_lt_of_ge (event ▸ ENat.natCast_le_natCast.2 later)) h.2.2

/-- One possible scale of intensity. The original affront sets the base degree,
with a minimum of one for actual punishment. Aggravating circumstances in later
choices increase severity. An ordinary new offense adds a charge at the base degree. -/
def Account.punitiveDegree (a : Account) (t : ℕ) : ℕ :=
  max 1 a.originalAffront + a.accruedAggravation (t + 1)

def GradedExecution (a : Account) (l : Life) : Prop :=
  ∀ t, l.severity t = if l.punished t then a.punitiveDegree t else 0

def NoOvercollection (a : Account) (l : Life) : Prop :=
  ∀ t, l.punished t = true → Warrant a t (l.collected t)

/-- Prompt execution at one unit per epoch while an uncovered balance remains.
This timing convention makes continuous execution a substantive requirement. -/
def PromptExecution (a : Account) (l : Life) : Prop :=
  ∀ t, Warrant a t (l.collected t) → l.punished t = true

/-- Every finite tranche of accrued, unsatisfied desert is eventually collected.
This measures gross assessments, so remitting a collectible balance can defeat it. -/
def MandatoryFullCollection (a : Account) (l : Life) : Prop :=
  a.satisfied = false → ∀ t (n : ℕ), (n : ℕ∞) ≤ a.assessed t → ∃ s ≥ t, n ≤ l.collected s

structure Justice (a : Account) (l : Life) : Prop where
  limited : NoOvercollection a l
  prompt : PromptExecution a l

theorem Justice.fullCollection {a : Account} {l : Life} (law : Justice a l) :
    a.remissionAt = ⊤ → MandatoryFullCollection a l := by
  intro noRemission uncovered t n assessed
  have grows : Monotone a.renewed :=
    monotone_nat_of_le_succ fun s => Nat.le_add_right (a.renewed s) _
  have available (s : ℕ) (hs : t ≤ s) : (n : ℕ∞) ≤ a.assessed s :=
    assessed.trans (add_le_add_right (ENat.natCast_le_natCast.2 (grows (Nat.succ_le_succ hs))) _)
  by_contra never
  have short (s : ℕ) (hs : t ≤ s) : l.collected s < n :=
    Nat.lt_of_not_le fun paid => never ⟨s, hs, paid⟩
  have progress (k : ℕ) : k ≤ l.collected (t + k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have later : t ≤ t + k := Nat.le_add_right t k
      have due := (ENat.natCast_lt_natCast.2 (short _ later)).trans_le (available _ later)
      have step := law.prompt _ ⟨uncovered, due, noRemission ▸ ENat.natCast_lt_top _⟩
      change k + 1 ≤ l.collected (t + k) + (l.punished (t + k)).toNat
      simpa only [step, Bool.toNat_true, Nat.add_le_add_iff_right] using ih
  exact (short _ (Nat.le_add_right t n)).not_ge (progress n)

structure Embodiment (l : Life) : Prop where
  experienced : ∀ t, l.punished t = true → l.conscious t
  dependent : ∀ t, l.conscious t → l.sustained t
  released : ∀ t, l.restored t → l.punished t = false
  intensity : ∀ t, 0 < l.severity t ↔ l.punished t = true

/-- Personal, conscious, punitive experience sustained at every postmortem epoch. -/
def ECT (l : Life) : Prop :=
  ∀ t, l.sustained t ∧ l.conscious t ∧ l.punished t = true

theorem satisfied_case_released {a : Account} {l : Life} (limit : NoOvercollection a l)
    (covered : a.satisfied = true) (t : ℕ) : l.punished t = false := by
  cases h : l.punished t with
  | false => rfl
  | true => exact Bool.noConfusion (covered.symm.trans (limit t h).1)

theorem ect_collects_each_unit {l : Life} (eternal : ECT l) (n : ℕ) :
    l.collected n = n := by
  induction n with
  | zero => rfl
  | succ t ih => simp [Life.collected, totalBefore, (eternal t).2.2] at ih ⊢; omega

/-- The necessary direction uses only the prohibition on excess. -/
theorem ect_requires_desert_at_each_epoch {a : Account} {l : Life} (limit : NoOvercollection a l)
    (ect : ECT l) : a.satisfied = false ∧ a.remissionAt = ⊤ ∧
      ∀ t : ℕ, (t : ℕ∞) < a.assessed t := by
  refine ⟨(limit 0 (ect 0).2.2).1, ?_, fun t => ?_⟩
  · by_contra finite
    have openAt := (limit a.remissionAt.toNat (ect _).2.2).2.2
    rw [ENat.natCast_toNat_eq_self.2 finite] at openAt
    exact lt_irrefl _ openAt
  · simpa only [ect_collects_each_unit ect t] using (limit t (ect t).2.2).2.1

/-- Exact time-sensitive criterion for uninterrupted punishment. -/
theorem ect_iff_desert_at_each_epoch {a : Account} {l : Life}
    (law : Justice a l) (life : Embodiment l) :
    ECT l ↔ a.satisfied = false ∧ a.remissionAt = ⊤ ∧
      ∀ t : ℕ, (t : ℕ∞) < a.assessed t := by
  refine ⟨ect_requires_desert_at_each_epoch law.limited, ?_⟩
  rintro ⟨uncovered, openCase, enough⟩
  have inForce (t : ℕ) : (t : ℕ∞) < a.remissionAt := openCase ▸ ENat.natCast_lt_top t
  have paid (t : ℕ) : l.collected t = t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have step := law.prompt t ⟨uncovered, by simpa only [ih] using enough t, inForce t⟩
      change l.collected t + (l.punished t).toNat = t + 1
      simp [step, ih]
  intro t
  have step := law.prompt t ⟨uncovered, by simpa only [paid t] using enough t, inForce t⟩
  have aware := life.experienced t step
  exact ⟨life.dependent t aware, aware, step⟩

theorem infinite_offense_yields_ect {a : Account} {l : Life}
    (law : Justice a l) (life : Embodiment l)
    (uncovered : a.satisfied = false) (openCase : a.remissionAt = ⊤)
    (infinite : a.original = ⊤) : ECT l :=
  (ect_iff_desert_at_each_epoch law life).2
    ⟨uncovered, openCase, fun t => by simp [Account.assessed, infinite]⟩

/-- Each fresh culpable choice can fund its own installment, even with zero opening debt. -/
theorem continual_rebellion_yields_ect {a : Account} {l : Life}
    (law : Justice a l) (life : Embodiment l) (uncovered : a.satisfied = false)
    (openCase : a.remissionAt = ⊤) (rebels : ∀ t, ∃ k, a.choice t = .rebel k) : ECT l := by
  have sufficient (n : ℕ) : n ≤ a.renewed n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      obtain ⟨k, choice⟩ := rebels t
      change t + 1 ≤ a.renewed t + (a.choice t).charge
      rw [choice, Choice.charge]
      omega
  exact (ect_iff_desert_at_each_epoch law life).2 ⟨uncovered, openCase,
    fun t => (ENat.natCast_lt_natCast.2 (sufficient (t + 1))).trans_le le_add_self⟩

theorem finite_opening_ect_iff {a : Account} {l : Life} {opening : ℕ}
    (law : Justice a l) (life : Embodiment l) (finite : a.original = opening) :
    ECT l ↔ a.satisfied = false ∧ a.remissionAt = ⊤ ∧
      ∀ t, t + 1 ≤ opening + a.renewed (t + 1) := by
  simp only [ect_iff_desert_at_each_epoch law life, Account.assessed, finite,
    ← ENat.natCast_add, ENat.natCast_lt_natCast, Nat.lt_iff_add_one_le]

/-- A finite opening charge plus the choices already made pays for every
installment already served. Future rebellion contributes nothing to this bound. -/
theorem finite_balance_never_overdrawn {a : Account} {l : Life} {opening : ℕ}
    (limit : NoOvercollection a l) (finite : a.original = opening) (t : ℕ) :
    l.collected t ≤ opening + a.renewed t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    change l.collected t + (l.punished t).toNat ≤ opening + a.renewed (t + 1)
    cases h : l.punished t with
    | false =>
      have grows : a.renewed t ≤ a.renewed (t + 1) := Nat.le_add_right _ _
      simpa only [Bool.toNat_false, Nat.add_zero] using ih.trans (Nat.add_le_add_left grows opening)
    | true =>
      have due := (limit t h).2.1
      rw [Account.assessed, finite, ← ENat.natCast_add, ENat.natCast_lt_natCast] at due
      exact due

/-- Without any timing premise, full collection and the prohibition on excess
give an exact criterion for unbounded cumulative punishment of an uncovered person. -/
theorem unbounded_collection_iff {a : Account} {l : Life}
    (limit : NoOvercollection a l) (full : MandatoryFullCollection a l)
    (uncovered : a.satisfied = false) :
    (∀ n, ∃ s, n < l.collected s) ↔ a.original = ⊤ ∨ ∀ n, ∃ t, n < a.renewed t := by
  constructor
  · intro unbounded
    by_cases infinite : a.original = ⊤
    · exact .inl infinite
    right
    have finite := (ENat.natCast_toNat_eq_self.2 infinite).symm
    intro n
    obtain ⟨s, hs⟩ := unbounded (a.original.toNat + n)
    have funded := finite_balance_never_overdrawn limit finite s
    exact ⟨s, by omega⟩
  · intro basis n
    obtain ⟨t, due⟩ : ∃ t, ((n + 1 : ℕ) : ℕ∞) ≤ a.assessed t := by
      obtain infinite | renews := basis
      · exact ⟨0, by simp [Account.assessed, infinite]⟩
      · obtain ⟨t, ht⟩ := renews n
        have grows : a.renewed t ≤ a.renewed (t + 1) := Nat.le_add_right _ _
        exact ⟨t, (ENat.natCast_le_natCast.2 (ht.trans_le grows)).trans le_add_self⟩
    obtain ⟨s, _, paid⟩ := full uncovered t (n + 1) due
    exact ⟨s, paid⟩

theorem finite_opening_requires_unbounded_new_desert {a : Account} {l : Life} {opening : ℕ}
    (limit : NoOvercollection a l) (finite : a.original = opening)
    (ect : ECT l) (bound : ℕ) : ∃ t, bound < a.renewed t := by
  have enough := (ect_requires_desert_at_each_epoch limit ect).2.2 (opening + bound)
  rw [Account.assessed, finite, ← ENat.natCast_add, ENat.natCast_lt_natCast] at enough
  exact ⟨opening + bound + 1, by omega⟩

theorem ect_requires_infinite_gravity_or_persistent_rebellion {a : Account} {l : Life}
    (limit : NoOvercollection a l) (ect : ECT l) :
    a.original = ⊤ ∨ ∀ s, ∃ t ≥ s, ∃ k, a.choice t = .rebel k := by
  by_cases infinite : a.original = ⊤
  · exact .inl infinite
  right
  intro s
  by_contra never
  have quiet (t : ℕ) (later : s ≤ t) : (a.choice t).charge = 0 := by
    cases h : a.choice t with
    | refrain => rfl
    | rebel k => exact (never ⟨t, later, k, h⟩).elim
  have flat (k : ℕ) : a.renewed (s + k) = a.renewed s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change a.renewed (s + k) + (a.choice (s + k)).charge = _
      rw [ih, quiet _ (Nat.le_add_right s k), Nat.add_zero]
  let opening := a.original.toNat
  have finite : a.original = (opening : ℕ∞) := (ENat.natCast_toNat_eq_self.2 infinite).symm
  have enough := (ect_requires_desert_at_each_epoch limit ect).2.2 (s + opening + a.renewed s)
  rw [Account.assessed, finite, ← ENat.natCast_add, ENat.natCast_lt_natCast,
    show s + opening + a.renewed s + 1 = s + (opening + a.renewed s + 1) by omega, flat] at enough
  omega

/-- Capacity here bounds the number of installments assessed per offense.
An infinite series of finite culpable acts distinguishes this from a lifetime bound. -/
def FiniteCapacityProportionality (a : Account) (capacity : ℕ) : Prop :=
  a.original ≤ (capacity : ℕ∞) ∧ ∀ t, (a.choice t).charge ≤ capacity

def LifetimePunitiveCeiling (l : Life) (capacity : ℕ) : Prop :=
  ∀ n, l.collected n ≤ capacity

theorem infinite_offense_exceeds_capacity {a : Account} (infinite : a.original = ⊤)
    (capacity : ℕ) : ¬ FiniteCapacityProportionality a capacity := by
  intro cap
  exact (not_le_of_gt (ENat.natCast_lt_top capacity)) (infinite ▸ cap.1)

theorem ect_exceeds_lifetime_ceiling {l : Life} (ect : ECT l) (capacity : ℕ) :
    ¬ LifetimePunitiveCeiling l capacity := by
  intro capped
  have bound := capped (capacity + 1)
  rw [ect_collects_each_unit ect] at bound
  omega

/-- At each sustained epoch there is a horizon at which this very person's
restoration is realized or sustaining them has ceased. -/
def RestorationHorizon (l : Life) : Prop :=
  ∀ t, l.sustained t → ∃ u ≥ t, l.restored u ∨ ¬ l.sustained u

theorem horizon_under_unending_sustenance {l : Life} (sustains : ∀ t, l.sustained t) :
    RestorationHorizon l ↔ ∀ t, ∃ u ≥ t, l.restored u := by
  constructor
  · intro good t
    obtain ⟨u, hu, home | ceased⟩ := good t (sustains t)
    · exact ⟨u, hu, home⟩
    · exact (ceased (sustains u)).elim
  · intro reaches t _
    obtain ⟨u, hu, home⟩ := reaches t
    exact ⟨u, hu, .inl home⟩

/-- The same person continues in restored communion at every epoch from some time on. -/
def SecureRestoration (l : Life) : Prop :=
  ∃ T, ∀ t ≥ T, l.sustained t ∧ l.restored t

def RestorativeGoodEnd (l : Life) : Prop :=
  SecureRestoration l ∨ ∃ T, ∀ t ≥ T, ¬ l.sustained t

theorem good_end_implies_restoration_horizon {l : Life} (good : RestorativeGoodEnd l) :
    RestorationHorizon l := by
  intro t _
  obtain ⟨T, home⟩ | ⟨T, ceased⟩ := good
  · exact ⟨max t T, le_max_left .., .inl (home _ (le_max_right ..)).2⟩
  · exact ⟨max t T, le_max_left .., .inr (ceased _ (le_max_right ..))⟩

theorem good_end_under_unending_sustenance {l : Life} (sustains : ∀ t, l.sustained t) :
    RestorativeGoodEnd l ↔ SecureRestoration l := by
  refine ⟨?_, Or.inl⟩
  rintro (secure | ⟨T, ceased⟩)
  · exact secure
  · exact (ceased T le_rfl (sustains T)).elim

theorem ect_excludes_restorative_good_end {l : Life} (life : Embodiment l) (ect : ECT l) :
    ¬ RestorativeGoodEnd l := by
  intro good
  obtain ⟨T, home⟩ := (good_end_under_unending_sustenance (fun t => (ect t).1)).1 good
  exact Bool.noConfusion ((life.released T (home T le_rfl).2).symm.trans (ect T).2.2)

/-! ## Execution of sentence and concrete families -/

private def installment (a : Account) (t paid : ℕ) : Bool :=
  decide (a.satisfied = false ∧ (paid : ℕ∞) < a.assessed t ∧ (t : ℕ∞) < a.remissionAt)

private def payments (a : Account) : ℕ → ℕ
  | 0 => 0
  | t + 1 => payments a t + (installment a t (payments a t)).toNat

/-- A court executes only accrued charges. Everyone in this witness is sustained
and conscious. The beneficiaries of satisfaction enter restored communion. -/
def administered (a : Account) : Life where
  punished t := installment a t (payments a t)
  conscious _ := True
  sustained _ := True
  restored _ := a.satisfied = true
  severity t := if installment a t (payments a t) then a.punitiveDegree t else 0

theorem administered_grades (a : Account) : GradedExecution a (administered a) := fun _ => rfl

private theorem collected_eq_payments (a : Account) (t : ℕ) :
    (administered a).collected t = payments a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (administered a).collected t + _ = payments a t + _
    rw [ih]
    rfl

theorem administered_justice (a : Account) : Justice a (administered a) := by
  have exactCharge (t : ℕ) :
      (administered a).punished t = true ↔ Warrant a t ((administered a).collected t) := by
    rw [collected_eq_payments]
    exact decide_eq_true_iff
  exact ⟨fun t => (exactCharge t).1, fun t => (exactCharge t).2⟩

theorem administered_embodiment (a : Account) : Embodiment (administered a) := by
  refine ⟨fun _ _ => trivial, fun _ _ => trivial,
    fun t h => satisfied_case_released (administered_justice a).limited h t, ?_⟩
  intro t
  rw [administered_grades a t]
  cases (administered a).punished t <;> simp [Account.punitiveDegree]

/-- Dignity fixes the opening duration charge. The finite affront remains available
when the court determines how severe an installment is for this offender. -/
def dignityAccount (affront : ℕ) (history : ℕ → Choice) : Account where
  original := offenseGravity affront ⊤
  choice := history
  satisfied := false
  originalAffront := affront

theorem infinite_dignity_duration_and_severity {affront : ℕ} (positive : 0 < affront)
    (history : ℕ → Choice) :
    let a := dignityAccount affront history
    ECT (administered a) ∧
      ∀ t, (administered a).severity t = affront + a.accruedAggravation (t + 1) := by
  let a := dignityAccount affront history
  have ect := infinite_offense_yields_ect (administered_justice a) (administered_embodiment a)
    rfl rfl ((gravity_at_infinite_dignity affront).2 positive)
  refine ⟨ect, fun t => ?_⟩
  change (administered a).severity t = affront + a.accruedAggravation (t + 1)
  rw [administered_grades a t, (ect t).2.2]
  exact congrArg (· + a.accruedAggravation (t + 1)) (max_eq_right positive)

theorem equally_enduring_sentences_differ_in_severity (affront : ℕ) (history : ℕ → Choice) :
    let lesser := administered (dignityAccount (affront + 1) history)
    let greater := administered (dignityAccount (affront + 2) history)
    ECT lesser ∧ ECT greater ∧ ∀ t, lesser.collected t = greater.collected t ∧
      lesser.severity t < greater.severity t := by
  obtain ⟨low, lowDegree⟩ := infinite_dignity_duration_and_severity (Nat.zero_lt_succ affront) history
  obtain ⟨high, highDegree⟩ := infinite_dignity_duration_and_severity
    (Nat.zero_lt_succ (affront + 1)) history
  refine ⟨low, high, fun t => ⟨(ect_collects_each_unit low t).trans
    (ect_collects_each_unit high t).symm, ?_⟩⟩
  rw [lowDegree, highDegree]
  exact Nat.add_lt_add_right (by omega) _

/-- With the same positive original affront, a fresh offense can aggravate the
experienced punishment even though both assessments already have infinite duration. -/
theorem fresh_offense_aggravates_infinite_sentence (k : ℕ) :
    let quiet := administered (dignityAccount 1 fun _ => .refrain)
    let rebel := administered (dignityAccount 1 fun _ => .rebel (k + 1))
    ECT quiet ∧ ECT rebel ∧ quiet.severity 0 < rebel.severity 0 := by
  obtain ⟨quiet, q⟩ := infinite_dignity_duration_and_severity (by decide : 0 < 1) (fun _ => .refrain)
  obtain ⟨rebel, r⟩ := infinite_dignity_duration_and_severity (by decide : 0 < 1)
    (fun _ => .rebel (k + 1))
  refine ⟨quiet, rebel, ?_⟩
  rw [q, r]
  simp [Account.accruedAggravation, dignityAccount, totalBefore, Choice.aggravation]

inductive Kin where
  | head | uncovered | beneficiary
  deriving DecidableEq

def household : Court Kin where
  head := .head
  representedDescendant p := p ≠ .head
  personallyParticipated p := p = .head
  guiltyOfOriginal _ := True

theorem household_headship : FederalHeadship household := by
  intro p
  cases p <;> simp [household]

theorem household_rejects_personal_agency : ¬ AccountabilityRequiresPersonalAgency household := by
  intro agency
  exact Kin.noConfusion (agency .uncovered trivial)

/-- The realist can supply an additional premise of participation. The two
households return identical forensic verdicts about every member. -/
theorem participation_can_preserve_both_principles :
    ∃ c : Court Kin, c.representedDescendant = household.representedDescendant ∧
      c.guiltyOfOriginal = household.guiltyOfOriginal ∧
      FederalHeadship c ∧ AccountabilityRequiresPersonalAgency c := by
  let c := { household with personallyParticipated := fun _ => True }
  have federal : FederalHeadship c := fun _ => ⟨fun _ => .inl trivial, fun _ => trivial⟩
  exact ⟨c, rfl, rfl, federal, (personal_agency_iff_participation federal).2
    (fun _ _ _ => trivial)⟩

inductive Ground where
  | infiniteDignity | renewedRebellion
  deriving DecidableEq

def Ground.gravity : Ground → ℕ∞
  | .infiniteDignity => offenseGravity 1 ⊤
  | .renewedRebellion => 1

/-- In the renewal witness the first installment answers the inherited count.
Each later installment answers one new choice of the uncovered person. -/
def familyAccount (g : Ground) (p : Kin) : Account where
  original := g.gravity
  choice t := if g = .renewedRebellion ∧ p = .uncovered ∧ 0 < t then .rebel 0 else .refrain
  satisfied := decide (p ≠ .uncovered)

def familyLife (g : Ground) (p : Kin) := administered (familyAccount g p)

/-- These clauses relate the family verdict, the original assessment, the execution
of sentence, and the very person's conscious experience in one interpretation. -/
structure FederalOrder (c : Court P) (gravity : ℕ∞) (accounts : P → Account)
    (lives : P → Life) : Prop where
  federal : FederalHeadship c
  assessedIfGuilty : ∀ p, c.guiltyOfOriginal p → (accounts p).original = gravity
  clearIfInnocent : ∀ p, ¬ c.guiltyOfOriginal p → (accounts p).original = 0
  justice : ∀ p, Justice (accounts p) (lives p)
  embodies : ∀ p, Embodiment (lives p)

theorem family_order (g : Ground) :
    FederalOrder household g.gravity (familyAccount g) (familyLife g) :=
  ⟨household_headship, fun _ _ => rfl, fun _ h => (h trivial).elim,
    fun _ => administered_justice _, fun _ => administered_embodiment _⟩

theorem renewal_charges_exactly_once (t : ℕ) :
    (familyAccount .renewedRebellion .uncovered).renewed (t + 1) = t := by
  induction t with
  | zero => decide
  | succ t ih =>
    change (familyAccount .renewedRebellion .uncovered).renewed (t + 1) +
      ((familyAccount .renewedRebellion .uncovered).choice (t + 1)).charge = t + 1
    rw [ih]
    simp [familyAccount, Choice.charge]

theorem family_ect (g : Ground) : ECT (familyLife g .uncovered) := by
  have law := (family_order g).justice Kin.uncovered
  have life := (family_order g).embodies Kin.uncovered
  cases g with
  | infiniteDignity =>
    exact infinite_offense_yields_ect law life (by decide) rfl ((gravity_at_infinite_dignity 1).2
      (by decide))
  | renewedRebellion =>
    apply (finite_opening_ect_iff (opening := 1) law life rfl).2
    exact ⟨by decide, rfl, fun t => by rw [renewal_charges_exactly_once]; omega⟩

/-- On the renewal route each ordinary new offense funds another installment.
The intensity of the experienced punishment stays at one throughout. -/
theorem renewal_severity_is_one (t : ℕ) : (familyLife .renewedRebellion .uncovered).severity t = 1 := by
  let a := familyAccount .renewedRebellion .uncovered
  have ordinary (n : ℕ) : a.accruedAggravation n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change a.accruedAggravation n + (a.choice n).aggravation = 0
      rw [ih]
      cases n <;> rfl
  have punished := (family_ect .renewedRebellion t).2.2
  change (administered a).punished t = true at punished
  change (administered a).severity t = 1
  rw [administered_grades a t, punished]
  change 1 + a.accruedAggravation (t + 1) = 1
  rw [ordinary]

/-- Both interpretations have distinct represented persons with the same original
guilt. One undergoes ECT. The other's satisfaction excludes double collection.
All uncovered charges in the model are collected in the finite-tranche sense. -/
theorem both_grounds_have_models (g : Ground) :
    FederalOrder household g.gravity (familyAccount g) (familyLife g) ∧
    (∀ p, MandatoryFullCollection (familyAccount g p) (familyLife g p)) ∧
    (Kin.uncovered ≠ Kin.beneficiary ∧
      ∀ p ∈ [Kin.uncovered, Kin.beneficiary], household.representedDescendant p ∧
        household.guiltyOfOriginal p ∧ ¬ household.personallyParticipated p) ∧
    ECT (familyLife g .uncovered) ∧ (familyAccount g .beneficiary).satisfied = true ∧
    ∀ t, (familyLife g .beneficiary).restored t ∧
      (familyLife g .beneficiary).punished t = false := by
  have law := family_order g
  refine ⟨law, fun p => (law.justice p).fullCollection rfl, ⟨by decide, ?_⟩, family_ect g,
    by cases g <;> decide, fun t => ⟨rfl, satisfied_case_released (law.justice _).limited rfl t⟩⟩
  intro p member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  obtain rfl | rfl := member <;> simp [household]

theorem distinct_costs_of_the_two_grounds :
    ((∀ t, (familyAccount .infiniteDignity .uncovered).choice t = .refrain) ∧
      ∀ cap, ¬ FiniteCapacityProportionality (familyAccount .infiniteDignity .uncovered) cap) ∧
    (FiniteCapacityProportionality (familyAccount .renewedRebellion .uncovered) 1 ∧
      ∀ cap, ¬ LifetimePunitiveCeiling (familyLife .renewedRebellion .uncovered) cap) := by
  refine ⟨⟨fun _ => rfl, infinite_offense_exceeds_capacity
    ((gravity_at_infinite_dignity 1).2 (by decide))⟩,
    ⟨⟨le_rfl, ?_⟩, ect_exceeds_lifetime_ceiling (family_ect _)⟩⟩
  intro t
  cases t <;> simp [familyAccount, Choice.charge]

/-! ## Countermodels isolating remission, timing and the end of sustenance -/

inductive GovernanceEnd where
  | communion | vindication
  deriving DecidableEq

/-- A standard specifies which ends suffice to justify continued sustenance.
The court and the person's history determine which ends are realized. -/
def RetributiveOrRestorativeEnd (sufficient : GovernanceEnd → Prop) (a : Account) (l : Life) : Prop :=
  ∀ t, l.sustained t →
    (sufficient .communion ∧ l.restored t) ∨
    (sufficient .vindication ∧ l.punished t = true ∧ Warrant a t (l.collected t))

theorem governance_and_personal_restoration_diverge (g : Ground) (sufficient : GovernanceEnd → Prop) :
    ((∀ p, RetributiveOrRestorativeEnd sufficient (familyAccount g p) (familyLife g p)) ↔
      sufficient .communion ∧ sufficient .vindication) ∧
    ¬ RestorativeGoodEnd (familyLife g .uncovered) := by
  refine ⟨?_, ect_excludes_restorative_good_end ((family_order g).embodies _) (family_ect g)⟩
  constructor
  · intro justified
    constructor
    · obtain ⟨good, _⟩ | ⟨_, _, due⟩ := justified .beneficiary 0 trivial
      · exact good
      · exact Bool.noConfusion due.1
    · obtain ⟨_, home⟩ | ⟨good, _⟩ := justified .uncovered 0 trivial
      · exact Bool.noConfusion home
      · exact good
  · rintro ⟨communion, vindication⟩ p t _
    cases p with
    | head | beneficiary => exact .inl ⟨communion, rfl⟩
    | uncovered =>
      have step := (family_ect g t).2.2
      exact .inr ⟨vindication, step, (family_order g).justice _ |>.limited t step⟩

theorem warranted_ect_can_fail_a_governance_standard (g : Ground) :
    let a := familyAccount g .uncovered
    let l := familyLife g .uncovered
    ECT l ∧ NoOvercollection a l ∧ ¬ RetributiveOrRestorativeEnd (· = .communion) a l := by
  refine ⟨family_ect g, ((family_order g).justice _).limited, ?_⟩
  intro good
  obtain ⟨_, home⟩ | ⟨h, _⟩ := good 0 trivial
  · exact Bool.noConfusion home
  · cases h

/-- A finite term of experienced punishment followed by personal restoration. -/
def finiteTerm (term : ℕ) : Life where
  punished t := decide (t < term)
  conscious _ := True
  sustained _ := True
  restored t := term ≤ t
  severity t := if t < term then 1 else 0

theorem finite_term_collected (term t : ℕ) : (finiteTerm term).collected t = min t term := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (finiteTerm term).collected t + (decide (t < term)).toNat = _
    rw [ih]
    by_cases h : t < term <;> simp [h] <;> omega

theorem finite_term_embodiment (term : ℕ) : Embodiment (finiteTerm term) := by
  refine ⟨fun _ _ => trivial, fun _ _ => trivial,
    fun t home => decide_eq_false (Nat.not_lt.mpr home), ?_⟩
  intro t
  by_cases h : t < term <;> simp [finiteTerm, h]

theorem finite_term_secure (term : ℕ) : SecureRestoration (finiteTerm term) :=
  ⟨term, fun _ later => ⟨trivial, later⟩⟩

/-- A competing valuation retains infinite divine dignity and caps the culpability
of the finite agent. The same original verdict and absence of new offenses are retained. -/
def cappedAccount (capacity : ℕ) : Account :=
  { familyAccount .infiniteDignity .uncovered with
    original := min (offenseGravity 1 ⊤) (capacity : ℕ∞) }

theorem finite_capacity_full_collection_and_restoration (capacity : ℕ) (positive : 0 < capacity) :
    let a := cappedAccount capacity
    let l := finiteTerm capacity
    FiniteCapacityProportionality a capacity ∧ a.satisfied = false ∧
      Justice a l ∧ MandatoryFullCollection a l ∧ Embodiment l ∧
      l.punished 0 = true ∧ l.collected capacity = capacity ∧ RestorativeGoodEnd l := by
  have initial : (cappedAccount capacity).original = (capacity : ℕ∞) := by
    change min (offenseGravity 1 ⊤) _ = _
    rw [(gravity_at_infinite_dignity 1).2 (by decide), min_eq_right le_top]
  have quiet (t : ℕ) : (cappedAccount capacity).renewed t = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => exact ih
  have assessed (t : ℕ) : (cappedAccount capacity).assessed t = (capacity : ℕ∞) := by
    rw [Account.assessed, quiet, initial, ENat.natCast_zero, add_zero]
  have warranted (t : ℕ) :
      Warrant (cappedAccount capacity) t ((finiteTerm capacity).collected t) ↔ t < capacity := by
    rw [Warrant, assessed, finite_term_collected, ENat.natCast_lt_natCast]
    change (false = false ∧ min t capacity < capacity ∧ (t : ℕ∞) < ⊤) ↔ t < capacity
    simp
  have law : Justice (cappedAccount capacity) (finiteTerm capacity) :=
    ⟨fun t h => (warranted t).2 (of_decide_eq_true h),
     fun t h => decide_eq_true ((warranted t).1 h)⟩
  exact ⟨⟨initial.le, fun _ => Nat.zero_le _⟩, rfl, law, law.fullCollection rfl,
    finite_term_embodiment capacity, decide_eq_true positive, (finite_term_collected _ _).trans
    (min_self _), .inl (finite_term_secure capacity)⟩

theorem infinite_warrant_iff_before_remission {a : Account} (uncovered : a.satisfied = false)
    (infinite : a.original = ⊤) (t paid : ℕ) :
    Warrant a t paid ↔ (t : ℕ∞) < a.remissionAt := by
  simp [Warrant, Account.assessed, uncovered, infinite]

/-- With prompt execution, release from an infinite unsatisfied assessment requires
the court to have discharged the sentence by the first unpunished epoch. -/
theorem release_of_infinite_balance_requires_remission {a : Account} {l : Life}
    (prompt : PromptExecution a l) (uncovered : a.satisfied = false) (infinite : a.original = ⊤)
    {t : ℕ} (released : l.punished t = false) : a.remissionAt ≤ (t : ℕ∞) := by
  apply le_of_not_gt
  intro before
  have due := (infinite_warrant_iff_before_remission uncovered infinite t (l.collected t)).2 before
  exact Bool.noConfusion (released.symm.trans (prompt t due))

/-- The discharge conclusion for secure communion depends on the duty to execute
every outstanding warrant promptly. Permanent forbearance can sustain the same
restored life when the court gives up that duty. -/
theorem secure_restoration_requires_discharge {a : Account} {l : Life}
    (prompt : PromptExecution a l) (life : Embodiment l) (uncovered : a.satisfied = false)
    (infinite : a.original = ⊤) (secure : SecureRestoration l) :
    ∃ r : ℕ, a.remissionAt = (r : ℕ∞) ∧ ∀ t ≥ r, ∀ paid, ¬ Warrant a t paid := by
  obtain ⟨T, home⟩ := secure
  have closed := release_of_infinite_balance_requires_remission prompt uncovered infinite
    (life.released T (home T le_rfl).2)
  have finite : a.remissionAt ≠ ⊤ := fun h => (ENat.natCast_lt_top T).not_ge (h ▸ closed)
  have event := (ENat.natCast_toNat_eq_self.2 finite).symm
  exact ⟨a.remissionAt.toNat, event, fun _ later => remission_extinguishes_warrants event later⟩

private theorem finite_term_leaves_infinite_assessment_uncollected {a : Account}
    (uncovered : a.satisfied = false) (infinite : a.original = ⊤) (term : ℕ) :
    ¬ MandatoryFullCollection a (finiteTerm term) := by
  intro full
  obtain ⟨s, _, beyond⟩ := full uncovered 0 (term + 1) (by simp [Account.assessed, infinite])
  rw [finite_term_collected] at beyond
  omega

/-- Forbearance can continue forever. Here the restored person still faces
an enforceable warrant at every later epoch, and the court forgoes prompt execution. -/
theorem unatoned_noncollection_countermodel (term : ℕ) (positive : 0 < term) :
    let a := familyAccount .infiniteDignity .uncovered
    let l := finiteTerm term
    a.remissionAt = ⊤ ∧ NoOvercollection a l ∧ Embodiment l ∧ l.punished 0 = true ∧
      SecureRestoration l ∧ (∀ t ≥ term, l.punished t = false ∧ Warrant a t (l.collected t)) ∧
      ¬ MandatoryFullCollection a l ∧ ¬ PromptExecution a l := by
  let a := familyAccount .infiniteDignity .uncovered
  have infinite : a.original = ⊤ := (gravity_at_infinite_dignity 1).2 (by decide)
  have due (t paid : ℕ) : Warrant a t paid :=
    (infinite_warrant_iff_before_remission rfl infinite t paid).2 (ENat.natCast_lt_top t)
  have off (t : ℕ) (later : term ≤ t) : (finiteTerm term).punished t = false :=
    decide_eq_false (Nat.not_lt.mpr later)
  exact ⟨rfl, fun t _ => due t _, finite_term_embodiment term, decide_eq_true positive,
    finite_term_secure term, fun t later => ⟨off t later, due t _⟩,
    finite_term_leaves_infinite_assessment_uncollected rfl infinite term,
    fun prompt => Bool.noConfusion ((off term le_rfl).symm.trans (prompt term (due term _)))⟩

/-- At the close of the finite term the court remits this sentence. The original
assessment remains infinite in the record. Every later warrant has been extinguished. -/
theorem unatoned_remission_countermodel (term : ℕ) (positive : 0 < term) :
    let a := { familyAccount .infiniteDignity .uncovered with remissionAt := (term : ℕ∞) }
    let l := finiteTerm term
    a.original = ⊤ ∧ a.satisfied = false ∧ a.remissionAt = (term : ℕ∞) ∧ Justice a l ∧
      Embodiment l ∧ l.punished 0 = true ∧ SecureRestoration l ∧
      (∀ t < term, Warrant a t (l.collected t)) ∧
      (∀ t ≥ term, l.restored t ∧ l.punished t = false ∧ ∀ paid, ¬ Warrant a t paid) ∧
      ¬ MandatoryFullCollection a l ∧ ¬ ECT l := by
  let a := { familyAccount .infiniteDignity .uncovered with remissionAt := (term : ℕ∞) }
  have infinite : a.original = ⊤ := (gravity_at_infinite_dignity 1).2 (by decide)
  have due (t paid : ℕ) : Warrant a t paid ↔ t < term :=
    (infinite_warrant_iff_before_remission rfl infinite t paid).trans ENat.natCast_lt_natCast
  have law : Justice a (finiteTerm term) :=
    ⟨fun t paid => (due t _).2 (of_decide_eq_true paid),
     fun t warrant => decide_eq_true ((due t _).1 warrant)⟩
  have life := finite_term_embodiment term
  have secure := finite_term_secure term
  exact ⟨infinite, rfl, rfl, law, life, decide_eq_true positive, secure,
    fun t before => (due t _).2 before,
    fun t later => ⟨later, life.released t later, remission_extinguishes_warrants rfl later⟩,
    finite_term_leaves_infinite_assessment_uncollected rfl infinite term,
    fun ect => ect_excludes_restorative_good_end life ect (.inl secure)⟩

private def alternate : Life where
  punished t := decide (t % 2 = 0)
  conscious _ := True
  sustained _ := True
  restored t := t % 2 = 1
  severity t := (decide (t % 2 = 0)).toNat

private theorem alternate_count (t : ℕ) : alternate.collected t = (t + 1) / 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change alternate.collected t + (decide (t % 2 = 0)).toNat = _
    rw [ih]
    by_cases even : t % 2 = 0 <;> simp [even] <;> omega

private theorem alternate_gaps (s : ℕ) : ∃ t ≥ s, alternate.punished t = false := by
  exact ⟨2 * s + 1, by omega, decide_eq_false (by omega)⟩

private theorem alternate_embodiment : Embodiment alternate := by
  refine ⟨fun _ _ => trivial, fun _ _ => trivial, ?_, ?_⟩
  · intro t (home : t % 2 = 1)
    exact decide_eq_false (by omega)
  · intro t
    by_cases even : t % 2 = 0 <;> simp [alternate, even]

private theorem alternating_restoration :
    (∀ t, alternate.sustained t ∧ alternate.conscious t) ∧
    RestorationHorizon alternate ∧ ¬ SecureRestoration alternate ∧ ¬ RestorativeGoodEnd alternate := by
  have recurs : RestorationHorizon alternate := fun s _ =>
    ⟨2 * s + 1, by omega, .inl (show (2 * s + 1) % 2 = 1 by omega)⟩
  have insecure : ¬ SecureRestoration alternate := by
    rintro ⟨T, secure⟩
    have even : (2 * T) % 2 = 1 := (secure (2 * T) (by omega)).2
    omega
  exact ⟨fun _ => ⟨trivial, trivial⟩, recurs, insecure, fun good =>
    insecure ((good_end_under_unending_sustenance (l := alternate) (fun _ => trivial)).1 good)⟩

/-- An installment every other epoch eventually collects every finite tranche
of an infinite assessment. Continuous ECT requires a timing premise as well. -/
theorem full_collection_with_arbitrarily_late_pauses :
    let a := familyAccount .infiniteDignity .uncovered
    ∃ l, Embodiment l ∧ NoOvercollection a l ∧ MandatoryFullCollection a l ∧
      (∀ s, ∃ t ≥ s, l.punished t = false) ∧ ¬ PromptExecution a l ∧
      (∀ t, l.sustained t ∧ l.conscious t) ∧
      RestorationHorizon l ∧ ¬ SecureRestoration l ∧ ¬ RestorativeGoodEnd l := by
  let a := familyAccount .infiniteDignity .uncovered
  have due (t : ℕ) : Warrant a t (alternate.collected t) := by
    refine ⟨rfl, ?_, ENat.natCast_lt_top _⟩
    change _ < offenseGravity 1 ⊤ + _
    rw [(gravity_at_infinite_dignity 1).2 (by decide), top_add]
    exact ENat.natCast_lt_top _
  refine ⟨alternate, alternate_embodiment, fun t _ => due t, ?_, alternate_gaps,
    fun prompt => Bool.noConfusion (prompt 1 (due 1)), alternating_restoration⟩
  intro _ t n _
  refine ⟨2 * (t + n), by omega, ?_⟩
  rw [alternate_count]
  omega

private def sparseRebellion : Account where
  original := 0
  choice t := if t % 2 = 0 then .rebel 0 else .refrain
  satisfied := false
  originalAffront := 0

private theorem sparse_matches_collection (t : ℕ) :
    sparseRebellion.renewed t = alternate.collected t := by
  apply congrArg (fun amount => totalBefore amount t)
  funext s
  by_cases even : s % 2 = 0 <;> simp [sparseRebellion, alternate, Choice.charge, even]

/-- Recurring actual rebellion with unbounded total gravity, prompt and complete
collection, and arbitrarily late respites. Timing matters on the renewal route. -/
theorem unbounded_rebellion_with_arbitrarily_late_pauses :
    ∃ a l, a.original = 0 ∧ a.satisfied = false ∧ FiniteCapacityProportionality a 1 ∧
      Justice a l ∧ MandatoryFullCollection a l ∧ Embodiment l ∧
      (∀ s, ∃ t ≥ s, a.choice t = .rebel 0) ∧ (∀ n, ∃ t, n < a.renewed t) ∧
      (∀ s, ∃ t ≥ s, l.punished t = false) ∧
      (∀ t, l.sustained t ∧ l.conscious t) ∧
      RestorationHorizon l ∧ ¬ SecureRestoration l ∧ ¬ RestorativeGoodEnd l := by
  have warranted (t : ℕ) :
      Warrant sparseRebellion t (alternate.collected t) ↔ alternate.punished t = true := by
    unfold Warrant Account.assessed
    rw [sparse_matches_collection]
    change (false = false ∧ _ < (0 : ℕ∞) + _ ∧ (t : ℕ∞) < ⊤) ↔ _
    rw [zero_add, ENat.natCast_lt_natCast]
    change (false = false ∧ alternate.collected t <
      alternate.collected t + (alternate.punished t).toNat ∧ (t : ℕ∞) < ⊤) ↔ _
    cases alternate.punished t <;> simp
  have law : Justice sparseRebellion alternate :=
    ⟨fun t => (warranted t).2, fun t => (warranted t).1⟩
  refine ⟨sparseRebellion, alternate, rfl, rfl, ⟨zero_le, ?_⟩, law, law.fullCollection rfl,
    alternate_embodiment, ?_, ?_, alternate_gaps, alternating_restoration⟩
  · intro t
    by_cases even : t % 2 = 0 <;> simp [sparseRebellion, Choice.charge, even]
  · exact fun s => ⟨2 * s, by omega, by simp [sparseRebellion]⟩
  · intro n
    refine ⟨2 * (n + 1), ?_⟩
    rw [sparse_matches_collection, alternate_count]
    omega

end DDF.Rivals.AugustinianReformedECT
