import DDF.Reality.TimeCausationAndPersistence
import DDF.Reality.JusticeRedressAndFinality

/-!
# Embodied resurrection and continuity

A return requires transmission of the whole nonempty bodily trace inventory
between the two endpoints. Each trace has at most one owner at each endpoint.
An inventory can be lost or divided. Universal restoration needs separate
evidence that every earthly body has a warranted return.

A personal record contains dated events and bonds to particular people. Its
fidelity is assessed against the earthly history, including the identity of each
other party. The two measures of harm track physical decay and moral corruption
at each renewed age. A remedy is assessed against the original victim's loss.
-/

namespace DDF.Theology.NewCreationResurrectionAndContinuity

open DDF.Reality.TimeCausationAndPersistence
open DDF.Reality.JusticeRedressAndFinality
open Relation

variable {A B Event Bond : Type*}

/-- Traces identify particular bodily constituents across the gap. Local ownership
is exclusive at each endpoint. The transmission evidence can be incomplete. -/
structure Passage (A B : Type*) where
  Trace : Type
  departing : A → Set Trace
  arriving : B → Set Trace
  transmitted : A → B → Trace → Prop
  separateDepartures : ∀ {t a c}, t ∈ departing a → t ∈ departing c → a = c
  separateArrivals : ∀ {t b d}, t ∈ arriving b → t ∈ arriving d → b = d
  lastDay : ℕ
  extraVacant : ℕ

def Passage.firstDay (p : Passage A B) : ℕ := p.lastDay + p.extraVacant + 2

inductive Stage (p : Passage A B) where
  | earthlyAt (body : A) (day : Fin (p.lastDay + 1))
  | renewedAt (body : B) (age : ℕ)

def Stage.earthly {p : Passage A B} (a : A) : Stage p := .earthlyAt a (Fin.last p.lastDay)
def Stage.renewed {p : Passage A B} (b : B) : Stage p := .renewedAt b 0

namespace Passage

variable (p : Passage A B)

/-- All departing traces must arrive together and each must have been conveyed. -/
def Warranted (a : A) (b : B) : Prop :=
  (p.departing a).Nonempty ∧ p.departing a = p.arriving b ∧
    ∀ t ∈ p.departing a, p.transmitted a b t

theorem partialMatching : PartialMatching p.Warranted where
  noSplit := by
    rintro a b d ⟨⟨t, ht⟩, hb, _⟩ ⟨_, hd, _⟩
    exact p.separateArrivals (hb ▸ ht) (hd ▸ ht)
  noFusion := by
    rintro a c b ⟨⟨t, ht⟩, ha, _⟩ ⟨_, hc, _⟩
    exact p.separateDepartures ht ((ha.trans hc.symm) ▸ ht)

/-- Two distinct arrivals each holding part of one departing inventory rule
out every candidate for the return of that source. -/
theorem split_prevents_return {a : A} {b d : B} {s t : p.Trace} (distinct : b ≠ d)
    (hs : s ∈ p.departing a) (ht : t ∈ p.departing a)
    (hb : s ∈ p.arriving b) (hd : t ∈ p.arriving d) : ¬ ∃ x, p.Warranted a x := by
  rintro ⟨x, _, inventory, _⟩
  exact distinct ((p.separateArrivals hb (inventory ▸ hs)).trans
    (p.separateArrivals (inventory ▸ ht) hd))

/-- An arrival holding traces from distinct earthly bodies cannot continue
either source, even if both traces were transmitted successfully. -/
theorem fusion_prevents_return {a c : A} {b : B} {s t : p.Trace} (distinct : a ≠ c)
    (ha : s ∈ p.departing a) (hc : t ∈ p.departing c)
    (hs : s ∈ p.arriving b) (ht : t ∈ p.arriving b) : ¬ ∃ x, p.Warranted x b := by
  rintro ⟨x, _, inventory, _⟩
  exact distinct ((p.separateDepartures ha (inventory.symm ▸ hs)).trans
    (p.separateDepartures (inventory.symm ▸ ht) hc))

theorem realizable_return :
    ∃ I : Setoid (A ⊕ B), (∀ a c, I.r (.inl a) (.inl c) → a = c) ∧
      (∀ b d, I.r (.inr b) (.inr d) → b = d) ∧
      ∀ a b, I.r (.inl a) (.inr b) ↔ p.Warranted a b :=
  (realizable_return_iff_partial_matching _).mpr p.partialMatching

def Total : Prop := ∀ a, ∃ b, p.Warranted a b

/-- A total population has a derived embedding. Its value is forced by the evidence. -/
noncomputable def returnBody (total : p.Total) : A ↪ B where
  toFun a := (total a).choose
  inj' := by
    intro a c eq
    change (total a).choose = (total c).choose at eq
    exact p.partialMatching.noFusion (eq ▸ (total a).choose_spec) (total c).choose_spec

theorem returnBody_spec (total : p.Total) (a : A) : p.Warranted a (p.returnBody total a) :=
  (total a).choose_spec

def date : Stage p → ℕ
  | .earthlyAt _ day => day
  | .renewedAt _ age => p.firstDay + age

def endpoint : Stage p → A ⊕ B
  | .earthlyAt a _ => .inl a
  | .renewedAt b _ => .inr b

/-- Within each life the stages connect to its boundary. Only warranted
transmissions generate edges between the lives. -/
inductive Step : Stage p → Stage p → Prop where
  | toDeath (a : A) (day) : Step (.earthlyAt a day) (.earthly a)
  | fromReturn (b : B) (age) : Step (.renewed b) (.renewedAt b age)
  | returns {a b} (h : p.Warranted a b) : Step (.earthly a) (.renewed b)

def bearerKey (s : Stage p) : Quotient p.partialMatching.stageIdentity :=
  Quotient.mk _ (p.endpoint s)

theorem lineage_iff_key (s t : Stage p) :
    EqvGen p.Step s t ↔ p.bearerKey s = p.bearerKey t := by
  constructor
  · intro path
    induction path with
    | rel _ _ edge =>
      cases edge with
      | toDeath | fromReturn => rfl
      | returns h => exact Quotient.sound h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
  · intro eq
    have related := Quotient.exact eq
    have early (a : A) (day) : EqvGen p.Step (.earthlyAt a day) (.earthly a) :=
      .rel _ _ (.toDeath a day)
    have late (b : B) (age) : EqvGen p.Step (.renewed b) (.renewedAt b age) :=
      .rel _ _ (.fromReturn b age)
    cases s with
    | earthlyAt a i =>
      cases t with
      | earthlyAt c j =>
        obtain rfl : a = c := related
        exact .trans _ _ _ (early a i) (.symm _ _ (early a j))
      | renewedAt b j =>
        exact .trans _ _ _ (early a i) (.trans _ _ _ (.rel _ _ (.returns related)) (late b j))
    | renewedAt b i =>
      cases t with
      | earthlyAt a j =>
        exact .symm _ _ (.trans _ _ _ (early a j)
          (.trans _ _ _ (.rel _ _ (.returns related)) (late b i)))
      | renewedAt d j =>
        obtain rfl : b = d := related
        exact .trans _ _ _ (.symm _ _ (late b i)) (late b j)

instance : PersistenceModel (Stage p) ℕ where
  date := p.date
  identity := EqvGen.setoid p.Step
  separates := by
    intro s t st ts path
    have same := Quotient.exact ((p.lineage_iff_key s t).mp path)
    have when := le_antisymm st ts
    cases s with
    | earthlyAt a i =>
      cases t with
      | earthlyAt c j =>
        obtain rfl : a = c := same
        exact congrArg _ (Fin.ext when)
      | renewedAt b j =>
        change i.val = p.lastDay + p.extraVacant + 2 + j at when
        have := i.isLt
        omega
    | renewedAt b i =>
      cases t with
      | earthlyAt a j =>
        change p.lastDay + p.extraVacant + 2 + i = j.val at when
        have := j.isLt
        omega
      | renewedAt d j =>
        obtain rfl : b = d := same
        exact congrArg _ (Nat.add_left_cancel when)

def sameBearer (a : A) (b : B) : Prop :=
  SameBearer (.earthly a : Stage p) (.renewed b)

/-- Attribution and rights agree with the independent bodily evidence. -/
theorem continuity_tests (a : A) (b : B) :
    (p.sameBearer a b ↔ p.Warranted a b) ∧
    ((∀ right : Bearer (Stage p) → Prop,
      right (bearerOf (.earthly a)) ↔ right (bearerOf (.renewed b))) ↔ p.sameBearer a b) ∧
    ((∀ s : Stage p, AttributableAt s (.earthly a) → AttributableAt s (.renewed b)) ↔
      p.sameBearer a b) := by
  refine ⟨(p.lineage_iff_key _ _).trans ⟨Quotient.exact, fun h => Quotient.sound h⟩,
    accountability_iff_sameBearer .., ?_⟩
  exact (historical_attribution_inclusion_iff ..).trans
    (and_iff_right (show p.lastDay ≤ p.firstDay by unfold firstDay; omega))

theorem embodied_return_across_gap {a : A} {b : B} (h : p.Warranted a b) :
    p.Step (.earthly a) (.renewed b) ∧ p.sameBearer a b ∧
    p.lastDay < p.lastDay + 1 ∧ p.lastDay + 1 < p.firstDay ∧
    ∀ s : Stage p, ¬ (p.lastDay < p.date s ∧ p.date s < p.firstDay) := by
  refine ⟨.returns h, (p.continuity_tests ..).1.mpr h, Nat.lt_succ_self _, ?_, ?_⟩
  · unfold firstDay
    omega
  · rintro (⟨a, i⟩ | ⟨b, j⟩) ⟨lo, hi⟩
    · exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ i.isLt)) lo
    · exact (Nat.not_lt_of_ge (Nat.le_add_right _ j)) hi

/-- With inhabitants on each side, the open gap is exactly the set of vacant dates. -/
theorem occupied_iff (a : A) (b : B) (day : ℕ) :
    (∃ s : Stage p, p.date s = day) ↔ day ≤ p.lastDay ∨ p.firstDay ≤ day := by
  constructor
  · rintro ⟨⟨_, i⟩ | ⟨_, j⟩, rfl⟩
    · exact Or.inl (Nat.le_of_lt_succ i.isLt)
    · exact Or.inr (Nat.le_add_right _ j)
  · rintro (early | late)
    · exact ⟨.earthlyAt a ⟨day, Nat.lt_succ_of_le early⟩, rfl⟩
    · exact ⟨.renewedAt b (day - p.firstDay), Nat.add_sub_of_le late⟩

end Passage

/-- An event and a bond with a particular other party are distinct facts. -/
abbrev Fact (Person Event Bond : Type*) := Event ⊕ (Bond × Person)

abbrev Record (Person Event Bond : Type*) := ℕ → Set (Fact Person Event Bond)

noncomputable def Passage.carry (p : Passage A B) (total : p.Total) :
    Fact A Event Bond → Fact B Event Bond
  | .inl e => .inl e
  | .inr (k, a) => .inr (k, p.returnBody total a)

theorem Passage.carry_injective (p : Passage A B) (total : p.Total) :
    Function.Injective (p.carry (Event := Event) (Bond := Bond) total) := by
  rintro (e | ⟨k, a⟩) (f | ⟨l, b⟩) h <;> simp_all [carry]

/-- A bond can be transported only to a warranted continuation of its partner. -/
def Passage.carryFacts (p : Passage A B) (facts : Set (Fact A Event Bond)) :
    Set (Fact B Event Bond) :=
  {q | match q with
    | .inl e => .inl e ∈ facts
    | .inr (k, b) => ∃ a, p.Warranted a b ∧ .inr (k, a) ∈ facts}

structure EarthlyPhase (A Event Bond : Type*) where
  history : A → Record A Event Bond
  decay : A → ℕ
  corruption : A → ℕ

structure RenewedPhase (B Event Bond : Type*) where
  /-- Memory can be inspected at every renewed age. -/
  memory : ℕ → B → Record B Event Bond
  decay : ℕ → B → ℕ
  corruption : ℕ → B → ℕ

namespace RenewedPhase

variable (r : RenewedPhase B Event Bond)

/-- Sum of both nonnegative burdens over the first n renewed days. -/
def exposure (b : B) : ℕ → ℕ
  | 0 => 0
  | n + 1 => exposure b n + r.decay n b + r.corruption n b

def Incorruptible (b : B) : Prop := ∀ n, r.exposure b n = 0

theorem zero_exposure_iff (b : B) (n : ℕ) :
    r.exposure b n = 0 ↔ ∀ k < n, r.decay k b = 0 ∧ r.corruption k b = 0 := by
  induction n with
  | zero => simp [exposure]
  | succ n ih =>
    constructor
    · intro total k hk
      change r.exposure b n + r.decay n b + r.corruption n b = 0 at total
      by_cases earlier : k < n
      · exact ih.mp (by omega) k earlier
      · obtain rfl : k = n := by omega
        exact ⟨by omega, by omega⟩
    · intro clean
      have past := ih.mpr fun k hk => clean k (Nat.lt_succ_of_lt hk)
      obtain ⟨hd, hc⟩ := clean n (Nat.lt_succ_self n)
      simp [exposure, past, hd, hc]

theorem incorruptible_iff (b : B) :
    r.Incorruptible b ↔ ∀ n, r.decay n b = 0 ∧ r.corruption n b = 0 :=
  ⟨fun h n => (r.zero_exposure_iff b (n + 1)).mp (h _) n (Nat.lt_succ_self _),
   fun h n => (r.zero_exposure_iff b n).mpr fun k _ => h k⟩

end RenewedPhase

variable (p : Passage A B) (e : EarthlyPhase A Event Bond) (r : RenewedPhase B Event Bond)

/-- Every earthly bond in this person's history has a continuing partner. -/
def PartnersReturn (a : A) : Prop :=
  ∀ day ≤ p.lastDay, ∀ k other, Sum.inr (k, other) ∈ e.history a day →
    ∃ partner, p.Warranted other partner

/-- A complete record covers the earthly history, contains no future entries
and preserves the record of each elapsed day at every later age. -/
structure Remembers (a : A) (b : B) : Prop where
  past : ∀ age day, day < p.firstDay → r.memory age b day =
    if day ≤ p.lastDay then p.carryFacts (e.history a day) else ∅
  partners : PartnersReturn p e a
  unseen : ∀ age day, p.firstDay + age < day → r.memory age b day = ∅
  retained : ∀ i j day, i ≤ j → day ≤ p.firstDay + i → r.memory i b day = r.memory j b day

theorem Remembers.of_memory_eq {a : A} {b d : B} {s : RenewedPhase B Event Bond}
    (h : Remembers p e r a b) (eq : ∀ age, r.memory age b = s.memory age d) :
    Remembers p e s a d where
  past age day hd := (congrFun (eq age) day).symm.trans (h.past age day hd)
  partners := h.partners
  unseen age day hd := (congrFun (eq age) day).symm.trans (h.unseen age day hd)
  retained i j day hij hd := (congrFun (eq i) day).symm.trans
    ((h.retained i j day hij hd).trans (congrFun (eq j) day))

def Fidelity (a : A) (b : B) : Prop := p.Warranted a b ∧ Remembers p e r a b

def Resurrection (a : A) (b : B) : Prop := Fidelity p e r a b ∧ r.Incorruptible b

theorem resurrection_iff (a : A) (b : B) :
    Resurrection p e r a b ↔ p.sameBearer a b ∧ Remembers p e r a b ∧
      ∀ age, r.decay age b = 0 ∧ r.corruption age b = 0 := by
  unfold Resurrection Fidelity
  rw [(p.continuity_tests ..).1, r.incorruptible_iff, and_assoc]

theorem historical_event_iff {a : A} {b : B} (h : Remembers p e r a b)
    (age day : ℕ) (past : day ≤ p.lastDay) (event : Event) :
    .inl event ∈ r.memory age b day ↔ .inl event ∈ e.history a day := by
  have before : day < p.firstDay := by unfold Passage.firstDay; omega
  rw [h.past age day before, ite_eq_left past]
  rfl

/-- The historical record reflects membership for events and for bonds
transported along the derived embedding of a total population. -/
theorem historical_fact_iff {a : A} {b : B} (h : Remembers p e r a b)
    (total : p.Total) (age day : ℕ) (past : day ≤ p.lastDay) (fact : Fact A Event Bond) :
    p.carry total fact ∈ r.memory age b day ↔ fact ∈ e.history a day := by
  have before : day < p.firstDay := by unfold Passage.firstDay; omega
  rw [h.past age day before, ite_eq_left past]
  cases fact with
  | inl => rfl
  | inr pair =>
    obtain ⟨k, other⟩ := pair
    change (∃ c, p.Warranted c (p.returnBody total other) ∧ _) ↔ _
    constructor
    · rintro ⟨c, hc, recorded⟩
      obtain rfl := p.partialMatching.noFusion hc (p.returnBody_spec total other)
      exact recorded
    · exact fun recorded => ⟨other, p.returnBody_spec total other, recorded⟩

/-- Each remembered bond identifies the continuing partner even when other
members of the population have no warranted return. -/
theorem remembered_bond_iff {a : A} {b : B} (h : Remembers p e r a b)
    (age day : ℕ) (past : day ≤ p.lastDay) (kind : Bond) (partner : B) :
    .inr (kind, partner) ∈ r.memory age b day ↔
      ∃ other, p.sameBearer other partner ∧ .inr (kind, other) ∈ e.history a day := by
  have before : day < p.firstDay := by unfold Passage.firstDay; omega
  rw [h.past age day before, ite_eq_left past]
  simp only [(p.continuity_tests ..).1]
  rfl

theorem resurrection_nonbranching {a : A} {b : B}
    (first : Resurrection p e r a b) :
    (∀ {d}, Resurrection p e r a d → b = d) ∧ (∀ {c}, Resurrection p e r c b → a = c) :=
  ⟨fun {_} h => p.partialMatching.noSplit first.1.1 h.1.1,
   fun {_} h => p.partialMatching.noFusion first.1.1 h.1.1⟩

/-- Renewed records receive the history of warranted predecessors and accumulate
the new body's subsequent experiences as their dates elapse. -/
def renew (later : B → Record B Event Bond) : RenewedPhase B Event Bond where
  memory age b day :=
    if day ≤ p.lastDay then
      {q | ∃ a, p.Warranted a b ∧ q ∈ p.carryFacts (e.history a day)}
    else if p.firstDay ≤ day ∧ day ≤ p.firstDay + age then later b day else ∅
  decay _ _ := 0
  corruption _ _ := 0

theorem renew_remembers (later : B → Record B Event Bond) {a : A} {b : B}
    (edge : p.Warranted a b) (partners : PartnersReturn p e a) :
    Remembers p e (renew p e later) a b := by
  refine ⟨?_, partners, ?_, ?_⟩
  · intro age day before
    by_cases past : day ≤ p.lastDay
    · simp only [renew, ite_eq_left past]
      ext q
      change (∃ c, p.Warranted c b ∧ _) ↔ _
      constructor
      · rintro ⟨c, hc, recorded⟩
        obtain rfl := p.partialMatching.noFusion hc edge
        exact recorded
      · exact fun recorded => ⟨a, edge, recorded⟩
    · simp [renew, past, Nat.not_le.mpr before]
  · intro age day future
    have past : ¬ day ≤ p.lastDay := by unfold Passage.firstDay at future; omega
    simp [renew, past, Nat.not_le.mpr future]
  · intro i j day ordered elapsed
    have still : day ≤ p.firstDay + j := by omega
    simp [renew, elapsed, still]

theorem renew_future (later : B → Record B Event Bond) (b : B) (age day : ℕ)
    (future : p.firstDay ≤ day) :
    (renew p e later).memory age b day = if day ≤ p.firstDay + age then later b day else ∅ := by
  have past : ¬ day ≤ p.lastDay := by unfold Passage.firstDay at future; omega
  simp [renew, past, future]

/-- A positive earthly burden strictly decreases at each renewed age of the survivor. -/
theorem resurrection_heals {a : A} {b : B}
    (restored : Resurrection p e r a b) (age : ℕ) :
    (0 < e.decay a → r.decay age b < e.decay a) ∧
    (0 < e.corruption a → r.corruption age b < e.corruption a) := by
  obtain ⟨hd, hc⟩ := ((resurrection_iff ..).mp restored).2.2 age
  rw [hd, hc]
  exact ⟨id, id⟩

theorem renew_classification (later : B → Record B Event Bond) (total : p.Total) (a : A) :
    (∀ b, Resurrection p e (renew p e later) a b ↔ p.returnBody total a = b) ∧
    ∃! b, Resurrection p e (renew p e later) a b := by
  have witness := p.returnBody_spec total a
  have classify (b : B) : Resurrection p e (renew p e later) a b ↔ p.returnBody total a = b := by
    constructor
    · exact fun h => p.partialMatching.noSplit witness h.1.1
    · rintro rfl
      exact ⟨⟨witness, renew_remembers p e later witness (fun _ _ _ other _ => total other)⟩,
        (RenewedPhase.incorruptible_iff ..).mpr (fun _ => ⟨rfl, rfl⟩)⟩
  exact ⟨classify, _, (classify _).mpr rfl, fun b h => ((classify b).mp h).symm⟩

theorem universal_restoration_iff (later : B → Record B Event Bond) :
    (∀ a, ∃! b, Resurrection p e (renew p e later) a b) ↔ p.Total := by
  constructor
  · intro allRestored a
    obtain ⟨b, restored, _⟩ := allRestored a
    exact ⟨b, restored.1.1⟩
  · exact fun total a => (renew_classification p e later total a).2

/-! ## Victim ownership and replacement -/

variable {Incident Good Choice Remedy : Type*}

/-- Transport both parties of the original incident along warranted returns. -/
def transportLoss (source : VictimLoss A Incident Good Choice) (offender victim : B)
    (_offender : p.Warranted source.wrong.offender offender)
    (_victim : p.Warranted source.wrong.victim victim) : VictimLoss B Incident Good Choice :=
  ⟨⟨offender, victim, source.wrong.event⟩, source.deprivedGood, source.required,
    source.nonzero, source.lostChoice⟩

theorem transported_victim (source : VictimLoss A Incident Good Choice) {offender victim : B}
    (ho : p.Warranted source.wrong.offender offender) (hv : p.Warranted source.wrong.victim victim) :
    p.sameBearer source.wrong.victim (transportLoss p source offender victim ho hv).wrong.victim :=
  (p.continuity_tests ..).1.mpr hv

/-- Redirecting a shipment changes only its recipient. -/
def deliverTo (b : B) (shipment : Redress B Incident Good Choice Remedy) :
    Redress B Incident Good Choice Remedy := {shipment with deliveredTo := b}

theorem delivery_iff (a : A) (b : B) (v : Verdict B Incident)
    (loss : VictimLoss B Incident Good Choice) (shipment : Redress B Incident Good Choice Remedy)
    (owner : p.Warranted a loss.wrong.victim) :
    EffectiveRedress v loss (deliverTo b shipment) ↔ p.sameBearer a b ∧
      ∀ c ≠ RedressCondition.reachesVictim, c.Holds v loss shipment := by
  have reaches : RedressCondition.Holds v loss (deliverTo b shipment) .reachesVictim ↔
      p.sameBearer a b := by
    change b = loss.wrong.victim ↔ _
    rw [(p.continuity_tests ..).1]
    exact ⟨fun eq => eq ▸ owner, fun h => p.partialMatching.noSplit h owner⟩
  have unchanged (c : RedressCondition) (h : c ≠ .reachesVictim) :
      c.Holds v loss (deliverTo b shipment) ↔ c.Holds v loss shipment := by
    cases c <;> first | exact (h rfl).elim | rfl
  constructor
  · intro effective
    exact ⟨reaches.mp (effective _), fun c h => (unchanged c h).mp (effective c)⟩
  · rintro ⟨same, other⟩ c
    by_cases hc : c = .reachesVictim
    · subst c
      exact reaches.mpr same
    · exact (unchanged c hc).mpr (other c hc)

/-- For a transported incident the victim's ownership follows from its construction. -/
theorem delivery_for_transported_loss (source : VictimLoss A Incident Good Choice)
    {offender victim : B} (ho : p.Warranted source.wrong.offender offender)
    (hv : p.Warranted source.wrong.victim victim) (b : B) (v : Verdict B Incident)
    (shipment : Redress B Incident Good Choice Remedy) :
    let loss := transportLoss p source offender victim ho hv
    EffectiveRedress v loss (deliverTo b shipment) ↔ p.sameBearer source.wrong.victim b ∧
      ∀ c ≠ RedressCondition.reachesVictim, c.Holds v loss shipment :=
  delivery_iff p _ b v _ shipment hv

/-- Qualitative comparison sees the entire memory and both burdens at every age. -/
def Alike (b d : B) : Prop :=
  ∀ n, r.memory n b = r.memory n d ∧ r.decay n b = r.decay n d ∧
    r.corruption n b = r.corruption n d

def ReplacementCopy (a : A) (b : B) : Prop :=
  ∃ original, p.Warranted a original ∧ Alike r original b ∧ original ≠ b

/-- An invariant test gives the same verdict on a restored person and a copy. -/
theorem no_qualitative_recognition {a : A} {original b : B}
    (restored : Resurrection p e r a original) (copy : ReplacementCopy p r a b)
    (test : B → Prop) (invariant : ∀ x y, Alike r x y → (test x ↔ test y)) :
    ¬ ∀ y, test y ↔ Resurrection p e r a y := by
  obtain ⟨other, edge, alike, apart⟩ := copy
  obtain rfl := p.partialMatching.noSplit edge restored.1.1
  intro recognizes
  have accepts := (recognizes _).mpr restored
  have misidentified := (recognizes b).mp ((invariant _ _ alike).mp accepts)
  exact apart ((resurrection_nonbranching p e r restored).1 misidentified)

/-- A copy can remember everything and remain healthy. A fully funded shipment
reaches the original victim exactly when it goes to the warranted body. -/
theorem replacement_copy_fails {a : A} {original b : B}
    (restored : Resurrection p e r a original) (copy : ReplacementCopy p r a b)
    (v : Verdict B Incident) (loss : VictimLoss B Incident Good Choice)
    (shipment : Redress B Incident Good Choice Remedy) (owner : p.Warranted a loss.wrong.victim)
    (adequate : ∀ c ≠ RedressCondition.reachesVictim, c.Holds v loss shipment) :
    Remembers p e r a b ∧ r.Incorruptible b ∧ ¬ Fidelity p e r a b ∧
      EffectiveRedress v loss (deliverTo original shipment) ∧
      ¬ RedressCondition.Holds v loss (deliverTo b shipment) .reachesVictim ∧
      ¬ EffectiveRedress v loss (deliverTo b shipment) := by
  obtain ⟨other, edge, alike, different⟩ := copy
  obtain rfl := p.partialMatching.noSplit edge restored.1.1
  obtain ⟨same, memory, clean⟩ := (resurrection_iff ..).mp restored
  have apart (h : p.Warranted a b) := different (p.partialMatching.noSplit edge h)
  refine ⟨?_, (r.incorruptible_iff _).mpr ?_, fun h => apart h.1,
    (delivery_iff p a _ v loss shipment owner).mpr ⟨same, adequate⟩, ?_,
    fun h => apart ((p.continuity_tests ..).1.mp
      ((delivery_iff p a b v loss shipment owner).mp h).1)⟩
  · exact memory.of_memory_eq p e r (fun age => (alike age).1)
  · intro age
    rw [← (alike age).2.1, ← (alike age).2.2]
    exact clean age
  · change b ≠ loss.wrong.victim
    intro eq
    exact apart (eq ▸ owner)

/-! ## A restored victim, a continuing neighbor, and a newly embodied copy -/

namespace Witness

inductive Experience where
  | injury | reunion
  deriving DecidableEq

inductive BondKind where
  | neighbor
  deriving DecidableEq

abbrev Body := Option Bool

def tracePassage (delay : ℕ) (intact : Bool → Prop) : Passage Bool Body where
  Trace := Bool
  departing a := {a}
  arriving b := {t | some t = b}
  transmitted a b t := t = a ∧ some t = b ∧ intact t
  separateDepartures := by
    intro t a c ha hc
    exact ha.symm.trans hc
  separateArrivals := by
    intro t b d hb hd
    exact hb.symm.trans hd
  lastDay := 1
  extraVacant := delay

theorem warranted_iff (delay : ℕ) (intact : Bool → Prop) (a : Bool) (b : Body) :
    (tracePassage delay intact).Warranted a b ↔ some a = b ∧ intact a := by
  constructor
  · intro h
    exact (h.2.2 a rfl).2
  · rintro ⟨rfl, survives⟩
    refine ⟨⟨a, rfl⟩, ?_, ?_⟩
    · ext t
      simp [tracePassage]
    · rintro t (rfl : t = a)
      exact ⟨rfl, rfl, survives⟩

def passage (delay : ℕ) := tracePassage delay (fun _ => True)

theorem returned (delay : ℕ) (a : Bool) : (passage delay).Warranted a (some a) :=
  (warranted_iff ..).mpr ⟨rfl, trivial⟩

theorem total (delay : ℕ) : (passage delay).Total := fun a => ⟨some a, returned delay a⟩

/-- The same inventories and dates can support partial survival. The blocked
transmission leaves one body without a successor and its lookalike without a predecessor. -/
theorem partial_survival (delay : ℕ) :
    let p := tracePassage delay (· = true)
    p.sameBearer true (some true) ∧ (∀ b, ¬ p.sameBearer false b) ∧
      (∀ a, ¬ p.sameBearer a (some false)) ∧ ¬ p.Total := by
  dsimp only
  simp only [(Passage.continuity_tests ..).1, warranted_iff, Passage.Total]
  simp

def earthly : EarthlyPhase Bool Experience BondKind where
  history a day := if a = false ∧ day = 1 then
    {.inl .injury, .inr (.neighbor, true)} else ∅
  decay _ := 2
  corruption _ := 1

def later (b : Body) (_ : ℕ) : Set (Fact Body Experience BondKind) :=
  if b = some false then {.inl .reunion} else ∅

/-- The new body receives the victim's complete qualitative profile. The other
earthly person is the neighbor named in the victim's record. -/
def population (delay : ℕ) : RenewedPhase Body Experience BondKind :=
  let healed := renew (passage delay) earthly later
  { healed with memory := fun age b => healed.memory age (some (b.getD false)) }

def earthlyLoss : VictimLoss Bool Experience Unit Unit :=
  ⟨⟨true, false, .injury⟩, (), 1, by decide, ()⟩

def loss : VictimLoss Body Experience Unit Unit :=
  transportLoss (passage 0) earthlyLoss (some true) (some false) (returned 0 true) (returned 0 false)

theorem loss_owner (delay : ℕ) : (passage delay).Warranted earthlyLoss.wrong.victim loss.wrong.victim :=
  returned delay false

def verdict : Verdict Body Experience := {loss.wrong}

def claim : RemedyClaim Body Experience Unit Unit Unit := ⟨some false, loss, (), 0⟩

def remedy : Redress Body Experience Unit Unit Unit where
  deliveredTo := some false
  good := ()
  quantity := 1
  credit c := if c = claim then 1 else 0
  budget cs := by
    classical
    by_cases hc : claim ∈ cs <;> simp [Finset.sum_ite_eq', hc]
  canUse b _ := b ≠ some true
  available b := { _choice : Unit | b ≠ some true }

theorem copy_remedial_capacities :
    (∀ g, remedy.canUse (some false) g ∧ remedy.canUse none g) ∧
      remedy.available (some false) = remedy.available none :=
  ⟨fun _ => ⟨(by decide : some false ≠ some true), (by decide : none ≠ some true)⟩, by
    ext choice
    change (some false ≠ some true) ↔ (none ≠ some true)
    decide⟩

private theorem funded (c : RedressCondition) (hc : c ≠ .reachesVictim) :
    c.Holds verdict loss remedy := by
  cases c with
  | reachesVictim => exact (hc rfl).elim
  | addressesDeprivation => exact ⟨rfl, claim, rfl, rfl, by simp [remedy, loss, transportLoss, earthlyLoss]⟩
  | receivable | restoresAgency =>
    change some false ≠ some true
    decide
  | condemnsWrong => rfl

theorem copy_delivery_condition_iff (c : RedressCondition) :
    c.Holds verdict loss (deliverTo none remedy) ↔ c ≠ .reachesVictim := by
  cases c with
  | reachesVictim =>
    exact iff_of_false (by decide : none ≠ some false) (fun h => h rfl)
  | addressesDeprivation | receivable | condemnsWrong | restoresAgency =>
    exact ⟨fun _ => by decide, fun h => funded _ h⟩

/-- The extra body has no earthly predecessor at all. It remembers even the
right neighbor. Only the restored victim receives the effective remedy. -/
theorem restored_victim_and_fresh_copy (delay : ℕ) :
    let p := passage delay
    let r := population delay
    Resurrection p earthly r false (some false) ∧
    ReplacementCopy p r false none ∧ (∀ a, ¬ p.sameBearer a none) ∧
    Remembers p earthly r false none ∧ r.Incorruptible none ∧
    ¬ Fidelity p earthly r false none ∧
    EffectiveRedress verdict loss (deliverTo (some false) remedy) ∧
    ¬ EffectiveRedress verdict loss (deliverTo none remedy) := by
  let p := passage delay
  let r := population delay
  have restored : Resurrection p earthly r false (some false) := by
    have memory := renew_remembers p earthly later (returned delay false)
      (fun _ _ _ other _ => total delay other)
    exact ⟨⟨returned delay false, memory.of_memory_eq p earthly _ (fun _ => rfl)⟩,
      (RenewedPhase.incorruptible_iff ..).mpr (fun _ => ⟨rfl, rfl⟩)⟩
  have copy : ReplacementCopy p r false none :=
    ⟨some false, returned delay false, fun _ => ⟨rfl, rfl, rfl⟩, Option.some_ne_none _⟩
  obtain ⟨memory, clean, fidelity, receives, _, misses⟩ :=
    replacement_copy_fails p earthly r restored copy verdict loss remedy (loss_owner delay) funded
  exact ⟨restored, copy, fun a h => Option.some_ne_none a
    ((warranted_iff ..).mp ((p.continuity_tests ..).1.mp h)).1,
    memory, clean, fidelity, receives, misses⟩

/-- The historical injury and bond remain accessible after healing. New
experience is accessible on its date, and the intervening day stays blank. -/
theorem renewed_life_has_a_past_and_a_future (delay age : ℕ) :
    let p := passage delay
    let r := population delay
    0 < earthly.decay false ∧ 0 < earthly.corruption false ∧
    r.decay age (some false) = 0 ∧ r.corruption age (some false) = 0 ∧
    .inl .injury ∈ r.memory age (some false) 1 ∧
    .inr (.neighbor, some true) ∈ r.memory age (some false) 1 ∧
    r.memory age (some false) 2 = ∅ ∧
    .inl .reunion ∈ r.memory age (some false) (p.firstDay + age) := by
  let p := passage delay
  obtain ⟨restored, _⟩ := restored_victim_and_fresh_copy delay
  obtain ⟨_, remembers, clean⟩ := (resurrection_iff ..).mp restored
  have future := renew_future p earthly later (some false) age (p.firstDay + age) (by omega)
  refine ⟨by decide, by decide, (clean age).1, (clean age).2, ?_, ?_, ?_, ?_⟩
  · apply (historical_event_iff p earthly _ remembers age 1 (le_refl 1) .injury).mpr
    simp [earthly]
  · apply (remembered_bond_iff p earthly _ remembers age 1 (le_refl 1) .neighbor (some true)).mpr
    exact ⟨true, (p.continuity_tests ..).1.mpr (returned delay true), by simp [earthly]⟩
  · have gap : 2 < p.firstDay := by dsimp [p, passage, tracePassage, Passage.firstDay]; omega
    simpa [p, passage, tracePassage] using remembers.past age 2 gap
  · change .inl .reunion ∈ (renew p earthly later).memory age (some false) (p.firstDay + age)
    simp [future, later]

/-- Keeping the bearer while erasing its history fails fidelity. A later
physical or moral relapse independently defeats lifelong incorruptibility. -/
theorem wipe_and_delayed_relapse (delay : ℕ) (physical : Bool) :
    let p := passage delay
    let r := population delay
    let wiped := {r with memory := fun _ _ _ => ∅}
    let relapse := {r with
      decay := fun n _ => if n = 1 ∧ physical = true then 1 else 0
      corruption := fun n _ => if n = 1 ∧ physical = false then 1 else 0}
    p.sameBearer false (some false) ∧ wiped.Incorruptible (some false) ∧
    ¬ Fidelity p earthly wiped false (some false) ∧
    Fidelity p earthly relapse false (some false) ∧
    relapse.exposure (some false) 1 = 0 ∧ ¬ relapse.Incorruptible (some false) := by
  dsimp only
  obtain ⟨restored, _⟩ := restored_victim_and_fresh_copy delay
  refine ⟨((passage delay).continuity_tests ..).1.mpr (returned delay false),
    (RenewedPhase.incorruptible_iff ..).mpr (fun _ => ⟨rfl, rfl⟩), ?_,
    ⟨restored.1.1, restored.1.2.of_memory_eq _ _ _ (fun _ => rfl)⟩,
    by simp [RenewedPhase.exposure], ?_⟩
  · intro faithful
    have keep := historical_event_iff (passage delay) earthly _ faithful.2 0 1 (by rfl) .injury
    exact (keep.mpr (by simp [earthly]) : False)
  · intro clean
    have day := (RenewedPhase.incorruptible_iff ..).mp clean 1
    cases physical <;> simp_all

end Witness

end DDF.Theology.NewCreationResurrectionAndContinuity
