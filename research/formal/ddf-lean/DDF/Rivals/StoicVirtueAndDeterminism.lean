import DDF.Foundations.ModalAndOntology
import DDF.Reality.GoodPrivationAndSuffering
import DDF.Reality.JusticeRedressAndFinality
import DDF.Foundations.AgencyChoiceAndIncentives
import Mathlib

/-!
# Stoic virtue, assent and providence

A practical impression singles out an act already judged due or exploitative in its
circumstances. The faculty of assent can endorse or withhold that act. The exercise of
this faculty belongs to the agent even when the entire history has sufficient causes.
Possession and distribution of external goods have a separate scale of selection value.

The same delivery is assessed twice below. One assessment asks about the victim's
flourishing through virtue. The other asks who actually receives the missing good.
Bereavement, torture and abuse can leave a person's assent intact. The invariance
result applies in that case whatever the external damage. The shipment model
addresses a specified good still deliverable to that victim.
-/

namespace DDF.Rivals.StoicVirtueAndDeterminism

open DDF.Foundations.AgencyChoiceAndIncentives (StrictDominance)
open DDF.Reality.GoodPrivationAndSuffering
  (WelfareHistory IndividualRedress SubsequentRestoration)
open DDF.Reality.JusticeRedressAndFinality
  (VictimLoss Redress RemedyClaim EffectiveRedress)

variable {P S : Type*}

/-! ## Appropriation and the dichotomy of control -/

inductive Impression (P : Type*) where
  | owedAid (bearer : P)
  | exploitation (bearer : P)
  deriving DecidableEq

abbrev Faculty (P : Type*) := Impression P → Bool

/-- The reasonable assent to each of the two kinds of practical impression. -/
def rightAssent : Faculty P
  | .owedAid _ => true
  | .exploitation _ => false

/-- Rational kinship allows a finite chain from one's own standpoint to any person.
The relation need not connect strangers directly. -/
structure Cosmopolis (P : Type*) where
  home : P
  kin : P → P → Prop
  reaches : ∀ p, Relation.ReflTransGen kin home p

/-- Concern begins with oneself and extends across every recognized tie. -/
def oikeiosis (city : Cosmopolis P) (circle : Set P) : Prop :=
  city.home ∈ circle ∧ ∀ p ∈ circle, ∀ q, city.kin p q → q ∈ circle

theorem oikeiosis_iff_universal (city : Cosmopolis P) (circle : Set P) :
    oikeiosis city circle ↔ circle = Set.univ := by
  constructor
  · rintro ⟨self, extend⟩
    apply Set.eq_univ_of_forall
    intro p
    induction city.reaches p with
    | refl => exact self
    | tail _ edge ih => exact extend _ ih _ edge
  · rintro rfl
    exact ⟨Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _⟩

/-- On this domain of social duties, a good disposition gives due aid and refuses
exploitation throughout an admissible circle of concern. -/
def Virtuous (city : Cosmopolis P) (a : Faculty P) : Prop :=
  ∃ circle, oikeiosis city circle ∧
    ∀ p ∈ circle, a (.owedAid p) = true ∧ a (.exploitation p) = false

theorem virtuous_iff_rightAssent (city : Cosmopolis P) (a : Faculty P) :
    Virtuous city a ↔ a = rightAssent := by
  constructor
  · rintro ⟨circle, hc, acts⟩
    obtain rfl := (oikeiosis_iff_universal city circle).1 hc
    funext i
    cases i with
    | owedAid p => exact (acts p (Set.mem_univ p)).1
    | exploitation p => exact (acts p (Set.mem_univ p)).2
  · rintro rfl
    exact ⟨Set.univ, (oikeiosis_iff_universal city _).2 rfl, fun _ _ => ⟨rfl, rfl⟩⟩

structure Situation (P : Type*) where
  upToUs : Faculty P
  preferredIndifferents : P → ℝ

/-- An observable belongs to the agent insofar as the agent's faculty settles its
value across all external circumstances. -/
def SettledByAssent {α : Type*} (observe : Situation P → α) : Prop :=
  ∀ x y, x.upToUs = y.upToUs → observe x = observe y

theorem settled_iff_factors_through_assent {α : Type*} (observe : Situation P → α) :
    SettledByAssent observe ↔ ∃! read : Faculty P → α, ∀ x, observe x = read x.upToUs :=
  ⟨fun settled => ⟨fun a => observe ⟨a, 0⟩, fun x => settled x ⟨x.upToUs, 0⟩ rfl,
      fun _ h => funext fun a => (h ⟨a, 0⟩).symm⟩,
   fun ⟨_, h, _⟩ x y same => by rw [h x, h y, same]⟩

/-- One external good per bearer. Holding the disposition fixed, additional stock
for someone with no loss to anyone is strictly preferable on the external scale. -/
def ExternallyPreferred (x y : Situation P) : Prop :=
  x.upToUs = y.upToUs ∧ (∀ p, x.preferredIndifferents p ≤ y.preferredIndifferents p) ∧
    ∃ p, x.preferredIndifferents p < y.preferredIndifferents p

/-- Intrinsic comparisons use the classical binary distinction of virtue and vice. -/
structure SoleIntrinsicGood (city : Cosmopolis P) (value : Situation P → ℝ) : Prop where
  indifference : ∀ x y, (Virtuous city x.upToUs ↔ Virtuous city y.upToUs) → value x = value y
  priority : ∀ x y, ¬ Virtuous city x.upToUs → Virtuous city y.upToUs → value x < value y

theorem dichotomy_of_control (city : Cosmopolis P) {value : Situation P → ℝ}
    (ethic : SoleIntrinsicGood city value) :
    SettledByAssent value ∧ ∀ p, ¬ SettledByAssent (fun x : Situation P => x.preferredIndifferents p) := by
  constructor
  · intro x y same
    exact ethic.indifference x y (by rw [same])
  · intro p settled
    have impossible := settled ⟨rightAssent, fun _ => 0⟩ ⟨rightAssent, fun _ => 1⟩ rfl
    exact zero_ne_one impossible

/-- To flourish is to attain a greatest intrinsic value among all lives in the model. -/
def VirtueSufficientForEudaimonia (city : Cosmopolis P) (value : Situation P → ℝ) : Prop :=
  ∀ x, Virtuous city x.upToUs ↔ ∀ y, value y ≤ value x

private def withhold : Faculty P := fun _ => false

private theorem withholding_lacks_virtue (city : Cosmopolis P) : ¬ Virtuous city withhold := by
  intro hv
  have h := congrFun ((virtuous_iff_rightAssent city _).1 hv) (.owedAid city.home)
  exact Bool.noConfusion h

/-- Both levels are attained. Every permitted cardinal scale is a recoding of them. -/
theorem intrinsic_two_levels (city : Cosmopolis P) (value : Situation P → ℝ)
    (ethic : SoleIntrinsicGood city value) :
    ∃ low high : ℝ, low < high ∧ ∀ x,
      (Virtuous city x.upToUs → value x = high) ∧
      (¬ Virtuous city x.upToUs → value x = low) := by
  let poor : Situation P := ⟨withhold, 0⟩
  let wise : Situation P := ⟨rightAssent, 0⟩
  have hp : ¬ Virtuous city poor.upToUs := withholding_lacks_virtue city
  have hw : Virtuous city wise.upToUs := (virtuous_iff_rightAssent city _).2 rfl
  refine ⟨value poor, value wise, ethic.priority _ _ hp hw, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    exact ethic.indifference _ _ (iff_of_true hx hw)
  · intro hx
    exact ethic.indifference _ _ (iff_of_false hx hp)

theorem eudaimonia_iff_virtue (city : Cosmopolis P) {value : Situation P → ℝ}
    (ethic : SoleIntrinsicGood city value) : VirtueSufficientForEudaimonia city value := by
  intro x
  have hw : Virtuous city (rightAssent : Faculty P) := (virtuous_iff_rightAssent city _).2 rfl
  constructor
  · intro hx y
    by_cases hy : Virtuous city y.upToUs
    · exact (ethic.indifference y x (iff_of_true hy hx)).le
    · exact (ethic.priority y x hy hx).le
  · intro maximal
    by_contra hx
    exact (ethic.priority x ⟨rightAssent, 0⟩ hx hw).not_ge (maximal ⟨rightAssent, 0⟩)

/-- The agent must answer every stranger's due claim even if refusing would yield
more external goods. A different assent policy loses against every external profile. -/
theorem cosmopolitan_duty_strictly_dominates (city : Cosmopolis P) {value : Situation P → ℝ}
    (ethic : SoleIntrinsicGood city value) :
    StrictDominance (fun a stock => value ⟨a, stock⟩) rightAssent ∧
      ∀ x, (∀ y, value y ≤ value x) → ∀ p,
        x.upToUs (.owedAid p) = true ∧ x.upToUs (.exploitation p) = false := by
  constructor
  · intro stock a ha
    exact ethic.priority ⟨a, stock⟩ ⟨rightAssent, stock⟩
      (fun hv => ha ((virtuous_iff_rightAssent city _).1 hv))
      ((virtuous_iff_rightAssent city _).2 rfl)
  · intro x hx p
    have h := (virtuous_iff_rightAssent city _).1 ((eudaimonia_iff_virtue city ethic x).2 hx)
    rw [h]
    exact ⟨rfl, rfl⟩

noncomputable def intrinsic (city : Cosmopolis P) (x : Situation P) : ℝ := by
  classical
  exact if Virtuous city x.upToUs then 1 else 0

theorem intrinsic_realizes_ethic (city : Cosmopolis P) : SoleIntrinsicGood city (intrinsic city) := by
  classical
  constructor
  · intro x y h
    simp only [intrinsic, h]
  · intro x y hx hy
    simp [intrinsic, hx, hy]

theorem preferred_gain_without_intrinsic_gain (city : Cosmopolis P) {value : Situation P → ℝ}
    (ethic : SoleIntrinsicGood city value) (x : Situation P) {gain : ℝ} (hg : 0 < gain) :
    ∃ y, ExternallyPreferred x y ∧ value x = value y := by
  refine ⟨⟨x.upToUs, fun p => x.preferredIndifferents p + gain⟩,
    ⟨rfl, fun p => le_add_of_nonneg_right hg.le, city.home, ?_⟩, ethic.indifference _ _ Iff.rfl⟩
  exact lt_add_of_pos_right _ hg

/-! ## Rational providence and the causality of assent -/

/-- The world's law presents an impression and acts through the agent's response.
Order is invariant even under error. Right assent advances a specified common good
on ordered states. This idealized encounter assumes effective action is feasible. -/
structure Logos (P S : Type*) where
  appearance : S → Impression P
  advance : S → Bool → S
  ordered : S → Prop
  commonGood : S → ℕ
  preserves : ∀ s, ordered s → ∀ b, ordered (advance s b)
  rationalEnd : ∀ s, ordered s → commonGood s < commonGood (advance s (rightAssent (appearance s)))

def synkatathesis (law : Logos P S) (a : Faculty P) (s : S) : Bool := a (law.appearance s)

def course (law : Logos P S) (a : Faculty P) (initial : S) : ℕ → S
  | 0 => initial
  | n + 1 => law.advance (course law a initial n) (synkatathesis law a (course law a initial n))

/-- A fixed starting world and settled disposition determine the whole history. -/
def Follows (law : Logos P S) (a : Faculty P) (initial : S) (path : ℕ → S) : Prop :=
  path 0 = initial ∧ ∀ n, path (n + 1) = law.advance (path n) (synkatathesis law a (path n))

theorem unique_providential_course (law : Logos P S) (a : Faculty P) (s : S) :
    ∃! path, Follows law a s path := by
  refine ⟨course law a s, ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro path hp
  funext n
  induction n with
  | zero => exact hp.1
  | succ n ih => rw [hp.2 n, ih, course]

theorem order_and_growth_along_wise_course (law : Logos P S) (s : S) (hs : law.ordered s) :
    (∀ n, law.ordered (course law rightAssent s n)) ∧
    StrictMono (fun n => law.commonGood (course law rightAssent s n)) := by
  have ordered : ∀ n, law.ordered (course law rightAssent s n) := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih => exact law.preserves _ ih _
  exact ⟨ordered, strictMono_nat_of_lt_succ (fun n => law.rationalEnd _ (ordered n))⟩

/-- Vary the moral reason while holding the person concerned fixed. -/
def Impression.opposite : Impression P → Impression P
  | .owedAid p => .exploitation p
  | .exploitation p => .owedAid p

/-- A local compatibilist test. The faculty discriminates between opposed reasons
concerning the same person. Changing the disposition under the original impression
can change the next world. Both counterfactuals use the same cosmic law. -/
def AnswerableAt (law : Logos P S) (a : Faculty P) (s : S) : Prop :=
  a (law.appearance s).opposite ≠ synkatathesis law a s ∧
  ∃ b : Faculty P, law.advance s (synkatathesis law b s) ≠ law.advance s (synkatathesis law a s)

/-- Time counts encounters. Stock counts successful responses to them. -/
structure CivicWorld where
  time : ℕ
  stock : ℕ
  deriving DecidableEq

def civicImpression (s : CivicWorld) : Impression Bool :=
  if s.time % 2 = 0 then .owedAid false else .exploitation true

def civicLogos : Logos Bool CivicWorld where
  appearance := civicImpression
  advance s b := ⟨s.time + 1, if b = rightAssent (civicImpression s) then s.stock + 1 else s.stock⟩
  ordered s := s.stock ≤ s.time
  commonGood := CivicWorld.stock
  preserves s hs b := by
    dsimp at *
    split <;> omega
  rationalEnd s _ := by simp

def contrary : Faculty P := fun i => !(rightAssent i)

/-- Both correct and culpably inverted assent are owned causes in the very same law.
The two policies face the same first impression and produce different public histories. -/
theorem compatibilist_witness :
    let start : CivicWorld := ⟨0, 0⟩
    ∀ a ∈ ({rightAssent, contrary} : Set (Faculty Bool)),
      (∃! path, Follows civicLogos a start path) ∧
      (∀ n, AnswerableAt civicLogos a (course civicLogos a start n)) ∧
      (∀ n, course civicLogos a start n =
        ⟨n, if a (.owedAid false) then n else 0⟩) := by
  intro start a ha
  have responsive (s : CivicWorld) :
      AnswerableAt civicLogos rightAssent s ∧ AnswerableAt civicLogos contrary s := by
    have diff : rightAssent (civicImpression s).opposite ≠ rightAssent (civicImpression s) := by
      cases civicImpression s <;> simp [Impression.opposite, rightAssent]
    have changed : civicLogos.advance s (synkatathesis civicLogos contrary s) ≠
        civicLogos.advance s (synkatathesis civicLogos rightAssent s) := by
      intro same
      have stock := congrArg CivicWorld.stock same
      simp [civicLogos, synkatathesis, contrary] at stock
    refine ⟨⟨diff, contrary, changed⟩, ⟨?_, rightAssent, changed.symm⟩⟩
    simpa [contrary, synkatathesis, civicLogos] using diff
  refine ⟨unique_providential_course _ _ _, ?_, ?_⟩
  · rcases ha with (rfl | h)
    · exact fun n => (responsive _).1
    · obtain rfl : a = contrary := h
      exact fun n => (responsive _).2
  · intro n
    induction n with
    | zero => simp [course, start]
    | succ n ih =>
      rw [course, ih]
      rcases ha with (rfl | h)
      · simp [synkatathesis, civicLogos, rightAssent]
      · obtain rfl : a = contrary := h
        simp [synkatathesis, civicLogos, contrary, rightAssent]

/-! ## The victim's two assessments -/

variable {Event Good Choice Remedy : Type*}

/-- Three observations of the same agents under a change of external fortune. -/
def moralHistory (value : Situation P → ℝ) (faculties : P → Faculty P)
    (before during after : P → ℝ) : WelfareHistory P :=
  ⟨fun p => value ⟨faculties p, before⟩, fun p => value ⟨faculties p, during⟩,
   fun p => value ⟨faculties p, after⟩⟩

theorem fixed_faculties_same_history (city : Cosmopolis P) {value : Situation P → ℝ}
    (ethic : SoleIntrinsicGood city value) (a : P → Faculty P)
    (b₁ d₁ r₁ b₂ d₂ r₂ : P → ℝ) :
    moralHistory value a b₁ d₁ r₁ = moralHistory value a b₂ d₂ r₂ := by
  unfold moralHistory
  congr 1 <;> funext p <;> exact ethic.indifference _ _ Iff.rfl

/-- Even an unrepaired external misfortune leaves intrinsic integrity intact when
assent is held fixed. Meeting baseline then requires no positive recovery. -/
theorem integrity_under_misfortune (city : Cosmopolis P) {value : Situation P → ℝ}
    (ethic : SoleIntrinsicGood city value) (a : P → Faculty P) (before during after : P → ℝ) (p : P) :
    let h := moralHistory value a before during after
    h.loss p = 0 ∧ IndividualRedress h p ∧ ¬ SubsequentRestoration h p := by
  have acute := ethic.indifference (⟨a p, before⟩) (⟨a p, during⟩) Iff.rfl
  have review := ethic.indifference (⟨a p, before⟩) (⟨a p, after⟩) Iff.rfl
  simp [moralHistory, WelfareHistory.loss, IndividualRedress, SubsequentRestoration, ← acute, ← review]

section Shipment

variable [DecidableEq P] (loss : VictimLoss P Event Good Choice)

/-- Stock of the deprived good physically delivered to the designated recipient. -/
def stockAt (recipient : P) (amount : ℕ) (p : P) : ℝ := if p = recipient then amount else 0

/-- A claim-indexed shipment. Even a misdirected shipment can carry the correct
paper credit, condemnation, and offer of restored choice. -/
noncomputable def shipment (remedy : Remedy) (recipient : P) (amount : ℕ) :
    Redress P Event Good Choice Remedy := by
  classical
  let key : RemedyClaim P Event Good Choice Remedy := ⟨loss.wrong.victim, loss, remedy, 0⟩
  exact {
    deliveredTo := recipient
    good := loss.deprivedGood
    quantity := amount
    credit := fun c => if c = key then amount else 0
    budget := fun cs => by
      by_cases hm : key ∈ cs <;> simp [Finset.sum_ite_eq', hm]
    canUse := fun _ _ => True
    available := fun _ => Set.univ }

theorem effective_shipment_iff (remedy : Remedy) (recipient : P) (amount : ℕ) :
    EffectiveRedress {loss.wrong} loss (shipment loss remedy recipient amount) ↔
      recipient = loss.wrong.victim ∧ loss.required ≤ amount := by
  classical
  constructor
  · intro he
    obtain ⟨_, c, _, _, hc⟩ := he .addressesDeprivation
    have budget := (shipment loss remedy recipient amount).budget {c}
    simp only [Finset.sum_singleton] at budget
    exact ⟨he .reachesVictim, hc.trans budget⟩
  · rintro ⟨hr, enough⟩ cond
    cases cond with
    | reachesVictim => exact hr
    | addressesDeprivation =>
      refine ⟨rfl, ⟨loss.wrong.victim, loss, remedy, 0⟩, rfl, rfl, ?_⟩
      simpa [shipment] using enough
    | receivable => trivial
    | condemnsWrong => exact Set.mem_singleton _
    | restoresAgency => exact Set.mem_univ _

/-- Give the external good weight `w` on the victim's well-being scale. Injury
removes the required stock, and only actual delivery to that bearer replenishes it. -/
def weightedHistory (inner : P → ℝ) (w : ℝ) (recipient : P) (amount : ℕ) : WelfareHistory P :=
  ⟨fun p => inner p + w * stockAt loss.wrong.victim loss.required p, inner,
   fun p => inner p + w * stockAt recipient amount p⟩

/-- Weight zero is the precise boundary at which the same historical injury has
zero intrinsic loss. Every strictly positive weight detects the whole missing stock. -/
theorem loss_at_weight (inner : P → ℝ) {w : ℝ} (hw : 0 ≤ w) (recipient : P) (amount : ℕ) :
    let h := weightedHistory loss inner w recipient amount
    h.loss loss.wrong.victim = w * loss.required ∧ (h.loss loss.wrong.victim = 0 ↔ w = 0) := by
  have hpos : (0 : ℝ) < loss.required := by exact_mod_cast loss.nonzero
  have hn := mul_nonneg hw hpos.le
  simp [weightedHistory, WelfareHistory.loss, stockAt, max_eq_right hn, hpos.ne']

/-- Repair of a positive intrinsic loss coincides with effective delivery exactly
on the positive-weight side. This compares independent welfare and claims tests. -/
theorem wound_and_redress_hinge (inner : P → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (remedy : Remedy) (recipient : P) (amount : ℕ) :
    SubsequentRestoration (weightedHistory loss inner w recipient amount) loss.wrong.victim ↔
      0 < w ∧ EffectiveRedress {loss.wrong} loss (shipment loss remedy recipient amount) := by
  have hpos : (0 : ℝ) < loss.required := by exact_mod_cast loss.nonzero
  rw [SubsequentRestoration, (loss_at_weight loss inner hw recipient amount).1,
    effective_shipment_iff]
  by_cases hr : recipient = loss.wrong.victim
  · subst recipient
    simp only [IndividualRedress, weightedHistory, stockAt, add_le_add_iff_left,
      true_and]
    constructor
    · rintro ⟨hp, hq⟩
      have hwp := (mul_pos_iff_of_pos_right hpos).1 hp
      exact ⟨hwp, by exact_mod_cast (le_of_mul_le_mul_left hq hwp)⟩
    · rintro ⟨hwp, hq⟩
      exact ⟨mul_pos hwp hpos, mul_le_mul_of_nonneg_left (by exact_mod_cast hq) hw⟩
  · simp [IndividualRedress, weightedHistory, stockAt, hr, Ne.symm hr]

/-- Among all shipments, does meeting this victim's baseline require effective
redress? A zero-quantity shipment tests necessity even in a one-person population. -/
theorem delivery_necessary_for_baseline_iff (inner : P → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (remedy : Remedy) :
    (∀ recipient amount,
      IndividualRedress (weightedHistory loss inner w recipient amount) loss.wrong.victim →
      EffectiveRedress {loss.wrong} loss (shipment loss remedy recipient amount)) ↔ 0 < w := by
  constructor
  · intro necessary
    by_contra! nonpos
    obtain rfl : w = 0 := le_antisymm nonpos hw
    have intact : IndividualRedress (weightedHistory loss inner 0 loss.wrong.victim 0)
        loss.wrong.victim := by simp [IndividualRedress, weightedHistory]
    exact loss.nonzero.not_ge ((effective_shipment_iff loss remedy loss.wrong.victim 0).1
      (necessary loss.wrong.victim 0 intact)).2
  · intro positive recipient amount meets
    have injured : 0 < (weightedHistory loss inner w recipient amount).loss loss.wrong.victim := by
      rw [(loss_at_weight loss inner hw recipient amount).1]
      exact mul_pos positive (by exact_mod_cast loss.nonzero)
    exact ((wound_and_redress_hinge loss inner hw remedy recipient amount).1 ⟨injured, meets⟩).2

/-- No predicate of the entire intrinsic welfare history can recognize effective
redress. Two shipments have the same quantity, good, incident, and moral history.
Changing the recipient alone changes whether this injured person's claim is met. -/
theorem no_intrinsic_test_for_delivery (city : Cosmopolis P) {value : Situation P → ℝ}
    (ethic : SoleIntrinsicGood city value) (a : P → Faculty P) (remedy : Remedy)
    (other : P) (distinct : other ≠ loss.wrong.victim) :
    let history := fun recipient => moralHistory value a
      (stockAt loss.wrong.victim loss.required) 0 (stockAt recipient loss.required)
    ¬ ∃ test : WelfareHistory P → Prop, ∀ recipient, test (history recipient) ↔
      EffectiveRedress {loss.wrong} loss (shipment loss remedy recipient loss.required) := by
  intro history
  exact DDF.Foundations.ModalAndOntology.no_readout_of_fiber_split (observe := history)
    (fixed_faculties_same_history city ethic a _ _ _ _ _ _)
    ((effective_shipment_iff loss remedy loss.wrong.victim loss.required).2 ⟨rfl, le_rfl⟩)
    (fun h => distinct ((effective_shipment_iff loss remedy other loss.required).1 h).1)

end Shipment

/-! ## A stranger's claim in a two-person city -/

def twoCitizens : Cosmopolis Bool where
  home := true
  kin p q := q = !p
  reaches p := by
    cases p with
    | false => exact .single rfl
    | true => exact .refl

/-- A stranger is denied one unit of care. Both routes are feasible and fully
funded. Every flourishing disposition endorses the due act of aid. Only the
shipment to the stranger effects redress, although both intrinsic histories agree. -/
theorem two_citizens_and_one_claim :
    let loss := DDF.Reality.JusticeRedressAndFinality.deniedCare
    let value := intrinsic twoCitizens
    let history := fun recipient => moralHistory value (fun _ => rightAssent)
      (stockAt false 1) 0 (stockAt recipient 1)
    (∀ x, (∀ y, value y ≤ value x) → synkatathesis civicLogos x.upToUs ⟨0, 0⟩ = true) ∧
      history false = history true ∧ (history true).loss false = 0 ∧
      EffectiveRedress {loss.wrong} loss (shipment loss () false 1) ∧
      ¬ EffectiveRedress {loss.wrong} loss (shipment loss () true 1) := by
  intro loss value history
  have ethic : SoleIntrinsicGood twoCitizens value := intrinsic_realizes_ethic _
  refine ⟨fun x hx => (cosmopolitan_duty_strictly_dominates _ ethic).2 x hx false |>.1,
    fixed_faculties_same_history _ ethic _ _ _ _ _ _ _, ?_, ?_, ?_⟩
  · exact (integrity_under_misfortune twoCitizens ethic (fun _ => rightAssent)
      (stockAt false 1) 0 (stockAt true 1) false).1
  · exact (effective_shipment_iff loss () false 1).2 ⟨rfl, le_rfl⟩
  · intro repaired
    exact Bool.noConfusion ((effective_shipment_iff loss () true 1).1 repaired).1

end DDF.Rivals.StoicVirtueAndDeterminism
