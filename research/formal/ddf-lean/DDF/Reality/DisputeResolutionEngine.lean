import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Foundations.ModalAndOntology
import Duper

/-! Semantic consequences of explicit constraints. Each disputed hinge has models on both sides. -/
namespace DDF.Reality.DisputeResolutionEngine

variable {M : Type*}

def ForcedBy (Core Q : M → Prop) : Prop := ∀ m, Core m → Q m
def RefutedBy (Core Q : M → Prop) : Prop := ∀ m, Core m → ¬ Q m
def Underdetermined (Core Q : M → Prop) : Prop :=
  (∃ m, Core m ∧ Q m) ∧ (∃ m, Core m ∧ ¬ Q m)
/-- Extensional agreement on an admissible domain with witnesses on both sides.
This criterion alone gives no causal or explanatory independence. -/
def ExactHinge (Core Q H : M → Prop) : Prop :=
  Underdetermined Core Q ∧ ForcedBy (fun m => Core m ∧ H m) Q ∧
    RefutedBy (fun m => Core m ∧ ¬ H m) Q

variable {C Q H : M → Prop}

theorem mutually_exclusive (consistent : ∃ m, C m) :
    ¬ (ForcedBy C Q ∧ RefutedBy C Q) ∧
    ¬ (ForcedBy C Q ∧ Underdetermined C Q) ∧
    ¬ (RefutedBy C Q ∧ Underdetermined C Q) := by
  unfold ForcedBy RefutedBy Underdetermined
  duper [consistent]

theorem trichotomy (C Q : M → Prop) :
    ForcedBy C Q ∨ RefutedBy C Q ∨ Underdetermined C Q := by
  classical
  by_cases yes : ∃ m, C m ∧ Q m
  · by_cases no : ∃ m, C m ∧ ¬ Q m
    · exact Or.inr (Or.inr ⟨yes, no⟩)
    · exact Or.inl fun m hm => by_contra fun h => no ⟨m, hm, h⟩
  · exact Or.inr (Or.inl fun m hm h => yes ⟨m, hm, h⟩)

theorem partition (consistent : ∃ m, C m) :
    (ForcedBy C Q ∨ RefutedBy C Q ∨ Underdetermined C Q) ∧
    ¬ (ForcedBy C Q ∧ RefutedBy C Q) ∧
    ¬ (ForcedBy C Q ∧ Underdetermined C Q) ∧
    ¬ (RefutedBy C Q ∧ Underdetermined C Q) :=
  ⟨trichotomy C Q, mutually_exclusive consistent⟩

theorem exactHinge_iff : ExactHinge C Q H ↔
    Underdetermined C Q ∧ (∀ m, C m → (H m ↔ Q m)) := by
  classical
  constructor
  · rintro ⟨u, pos, neg⟩
    exact ⟨u, fun m c => ⟨fun h => pos m ⟨c, h⟩,
      fun q => by_contra fun h => neg m ⟨c, h⟩ q⟩⟩
  · rintro ⟨u, law⟩
    exact ⟨u, fun m h => (law m h.1).1 h.2, fun m h q => h.2 ((law m h.1).2 q)⟩

theorem exact_hinges_agree {K : M → Prop} (h : ExactHinge C Q H) (k : ExactHinge C Q K) :
    ∀ m, C m → (H m ↔ K m) := fun m c =>
  ((exactHinge_iff.mp h).2 m c).trans (((exactHinge_iff.mp k).2 m c).symm)

/-- A computable decision on a supplied catalogue. An empty admissible catalogue has its own result. -/
inductive Verdict | inconsistent | forced | refuted | underdetermined
  deriving DecidableEq, Repr

def resolveCatalogue (models : List M) (C Q : M → Prop) [DecidablePred C] [DecidablePred Q] : Verdict :=
  match models.any (fun m => decide (C m ∧ Q m)), models.any (fun m => decide (C m ∧ ¬ Q m)) with
  | true, true => .underdetermined
  | true, false => .forced
  | false, true => .refuted
  | false, false => .inconsistent

/-- Coverage licenses a verdict about the whole admissible domain. -/
structure Catalogue (C : M → Prop) where
  models : List M
  covers : ∀ m, C m → m ∈ models

def resolve (catalogue : Catalogue C) (Q : M → Prop) [DecidablePred C] [DecidablePred Q] :
    Verdict := resolveCatalogue catalogue.models C Q

def Verdict.Sound (C Q : M → Prop) : Verdict → Prop
  | .inconsistent => ¬ ∃ m, C m
  | .forced => (∃ m, C m) ∧ ForcedBy C Q
  | .refuted => (∃ m, C m) ∧ RefutedBy C Q
  | .underdetermined => Underdetermined C Q

theorem resolveCatalogue_correct (models : List M) (C Q : M → Prop)
    [DecidablePred C] [DecidablePred Q] :
    (resolveCatalogue models C Q).Sound (fun m => m ∈ models ∧ C m) Q := by
  unfold resolveCatalogue
  split <;> simp_all [Verdict.Sound, ForcedBy, RefutedBy, Underdetermined] <;> grind

theorem resolve_correct (catalogue : Catalogue C) (Q : M → Prop)
    [DecidablePred C] [DecidablePred Q] :
    (resolve catalogue Q).Sound C Q := by
  have domain : (fun m => m ∈ catalogue.models ∧ C m) = C := by
    funext m
    exact propext ⟨And.right, fun h => ⟨catalogue.covers m h, h⟩⟩
  simpa only [resolve, domain] using resolveCatalogue_correct catalogue.models C Q

theorem incomplete_catalogue_example :
    resolveCatalogue [true] (fun _ => True) (· = true) = .forced ∧
      Underdetermined (fun _ : Bool => True) (· = true) :=
  ⟨rfl, ⟨true, trivial, rfl⟩, ⟨false, trivial, by decide⟩⟩

namespace MeaningPressure

/-- Residual loss is measured in units of good. Embodiment and attachment scale its salience. -/
structure Episode where
  predictionError : ℕ
  lossOfGood : ℕ
  replacementCredit : ℕ
  attachment : ℕ
  bodilySensitivity : ℕ
  pressure : ℕ

structure Core (e : Episode) : Prop where
  expected : e.predictionError = 0
  irreplaceable : e.replacementCredit = 0
  loss : 0 < e.lossOfGood
  attached : 0 < e.attachment
  embodied : 0 < e.bodilySensitivity
  appraisal : e.bodilySensitivity * e.attachment * (e.lossOfGood - e.replacementCredit) ≤ e.pressure

theorem pressure_floor {e : Episode} (c : Core e) : e.lossOfGood ≤ e.pressure := by
  have gain := Nat.mul_pos c.embodied c.attached
  have floor := c.appraisal
  rw [c.irreplaceable, Nat.sub_zero] at floor
  exact (Nat.le_mul_of_pos_left _ gain).trans floor

theorem surprise_necessity_refuted :
    RefutedBy Core (fun e => 0 < e.pressure → 0 < e.predictionError) := by
  intro e c necessity
  have surprised := necessity (lt_of_lt_of_le c.loss (pressure_floor c))
  simp [c.expected] at surprised

def anticipated (n : ℕ) : Episode := ⟨0, n + 1, 0, 1, 1, n + 1⟩

theorem anticipated_core (n : ℕ) : Core (anticipated n) := by
  constructor <;> simp [anticipated]

theorem high_expected_loss_forced (threshold : ℕ) :
    ForcedBy (fun e => Core e ∧ threshold ≤ e.lossOfGood)
      (fun e => e.predictionError = 0 ∧ threshold ≤ e.pressure) :=
  fun _ c => ⟨c.1.expected, c.2.trans (pressure_floor c.1)⟩

theorem expected_loss_can_be_arbitrarily_high (n : ℕ) :
    ∃ e, Core e ∧ e.predictionError = 0 ∧ n < e.pressure :=
  ⟨anticipated n, anticipated_core n, rfl, Nat.lt_succ_self n⟩

/-- Holding all inputs fixed, every observation at or above the appraisal floor is compatible. -/
theorem pressure_range {e : Episode} (h : Core e) (observed : ℕ) :
    Core { e with pressure := observed } ↔
      e.bodilySensitivity * e.attachment * (e.lossOfGood - e.replacementCredit) ≤ observed :=
  ⟨fun k => k.appraisal, fun bound => { h with appraisal := bound }⟩

end MeaningPressure

namespace Inheritance

inductive Person | ancestor | child deriving DecidableEq

/-- All accountability predicates concern the same historical act. Charges are assessed separately. -/
structure Case where
  committed : Person → Prop
  volunteered : Person → Prop
  culpable : Person → Prop
  exposure : ℕ
  baselineRisk : ℕ
  childRisk : ℕ
  ancestorAssessment : ℕ
  childPersonalCharge : ℕ
  householdRecourse : Bool
  childDebit : ℕ

structure Core (c : Case) : Prop where
  agency : ∀ p, c.culpable p → c.committed p ∨ c.volunteered p
  ancestorAct : c.committed .ancestor ∧ c.culpable .ancestor
  descendantAbsent : ¬ c.committed .child
  noComplicity : ¬ c.volunteered .child
  exposed : 0 < c.exposure
  transmission : c.baselineRisk + c.exposure ≤ c.childRisk
  assessed : 0 < c.ancestorAssessment
  personalBasis : 0 < c.childPersonalCharge → c.culpable .child
  collection : c.childDebit = c.childPersonalCharge +
    (if c.householdRecourse then c.ancestorAssessment else 0)

theorem inherited_guilt_refuted : RefutedBy Core (fun c => c.culpable .child) := by
  intro c k guilty
  exact (k.agency _ guilty).elim k.descendantAbsent k.noComplicity

theorem vulnerability_without_guilt_forced :
    ForcedBy Core (fun c => c.baselineRisk < c.childRisk ∧ ¬ c.culpable .child) := by
  intro c k
  exact ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right k.exposed) k.transmission,
    inherited_guilt_refuted c k⟩

def family (recourse : Bool) : Case where
  committed p := p = .ancestor
  volunteered _ := False
  culpable p := p = .ancestor
  exposure := 2
  baselineRisk := 1
  childRisk := 3
  ancestorAssessment := 4
  childPersonalCharge := 0
  householdRecourse := recourse
  childDebit := if recourse then 4 else 0

theorem family_core (b : Bool) : Core (family b) := by
  cases b <;> constructor <;> simp [family]

def NonpersonalLiability (c : Case) : Prop := 0 < c.childDebit ∧ ¬ c.culpable .child

theorem recourse_exact :
    ExactHinge Core NonpersonalLiability (fun c => c.householdRecourse = true) := by
  apply exactHinge_iff.mpr
  refine ⟨⟨⟨family true, family_core _, by simp [NonpersonalLiability, family]⟩,
    ⟨family false, family_core _, by simp [NonpersonalLiability, family]⟩⟩, ?_⟩
  intro c k
  have innocent := inherited_guilt_refuted c k
  have personal : c.childPersonalCharge = 0 := by
    by_contra! positive
    exact innocent (k.personalBasis (Nat.pos_of_ne_zero positive))
  cases hb : c.householdRecourse <;>
    simp [NonpersonalLiability, k.collection, hb, personal, innocent, k.assessed]

theorem risk_range {c : Case} (h : Core c) (observed : ℕ) :
    Core { c with childRisk := observed } ↔ c.baselineRisk + c.exposure ≤ observed :=
  ⟨fun k => k.transmission, fun bound => { h with transmission := bound }⟩

/-- Exposure raises the guaranteed floor. Observed risk can reverse the ordering
in two cases with the same baseline. -/
theorem observed_risk_can_reverse :
    ∃ a b, Core a ∧ Core b ∧ a.baselineRisk = b.baselineRisk ∧
      a.exposure < b.exposure ∧ b.childRisk < a.childRisk := by
  let a := { family false with exposure := 1, childRisk := 100 }
  exact ⟨a, family false, by constructor <;> simp [a, family], family_core false,
    rfl, by decide, by decide⟩

end Inheritance

namespace PunitiveJustice

/-- One unit of conscious punitive exposure per epoch until release. An absent release date
means continued exposure. An absent initial ceiling means infinite original weight. -/
structure Ledger where
  initialCeiling : Option ℕ
  newLiability : ℕ → ℕ
  accrues : Monotone newLiability
  release : Option ℕ

def PunishedAt (l : Ledger) (t : ℕ) : Prop :=
  match l.release with | none => True | some r => t < r

def served (l : Ledger) (t : ℕ) : ℕ :=
  match l.release with | none => t | some r => min t r

/-- Cumulative liability available through the indicated epoch. -/
def ChargeableAt (l : Ledger) (t n : ℕ) : Prop :=
  match l.initialCeiling with
  | none => True
  | some k => n ≤ k + l.newLiability t

def Chargeable (l : Ledger) (n : ℕ) : Prop := ∃ t, ChargeableAt l t n

theorem chargeableAt_mono {l : Ledger} {s t n : ℕ} (hst : s ≤ t) :
    ChargeableAt l s n → ChargeableAt l t n := by
  cases hk : l.initialCeiling with
  | none => simp [ChargeableAt, hk]
  | some k =>
    intro h
    simp only [ChargeableAt, hk] at h ⊢
    exact h.trans (Nat.add_le_add_left (l.accrues hst) k)

def ECT (l : Ledger) : Prop := ∀ t, PunishedAt l t
def InfiniteGuiltWeight (l : Ledger) : Prop := l.initialCeiling = none
def UnendingPerpetualRebellion (l : Ledger) : Prop := ∀ b, ∃ t, b < l.newLiability t
def UnboundedBasis (l : Ledger) : Prop := InfiniteGuiltWeight l ∨ UnendingPerpetualRebellion l

/-- Justice bounds each served amount by the assessment accrued by that epoch. Full collection is a separate
non-remission rule requiring every assessable amount eventually to be served. -/
def Proportional (l : Ledger) : Prop := ∀ t, ChargeableAt l t (served l t)
def FullCollection (l : Ledger) : Prop := ∀ n, Chargeable l n → ∃ t, n ≤ served l t

theorem ect_iff_no_release (l : Ledger) : ECT l ↔ l.release = none := by
  cases hr : l.release with
  | none => simp [ECT, PunishedAt, hr]
  | some r =>
    simp only [ECT, PunishedAt, hr, reduceCtorEq, iff_false]
    exact fun h => (lt_irrefl r) (h r)

theorem basis_iff_chargeable (l : Ledger) : UnboundedBasis l ↔ ∀ n, Chargeable l n := by
  cases hk : l.initialCeiling with
  | none => simp [UnboundedBasis, InfiniteGuiltWeight, Chargeable, ChargeableAt, hk]
  | some k =>
    simp only [UnboundedBasis, InfiniteGuiltWeight, UnendingPerpetualRebellion,
      Chargeable, ChargeableAt, hk, reduceCtorEq, false_or]
    constructor
    · intro h n
      obtain ⟨t, ht⟩ := h n
      exact ⟨t, by omega⟩
    · intro h b
      obtain ⟨t, ht⟩ := h (k + b + 1)
      exact ⟨t, by omega⟩

theorem ect_requires_basis {l : Ledger} (prop : Proportional l) (e : ECT l) : UnboundedBasis l := by
  have hr := (ect_iff_no_release l).mp e
  exact (basis_iff_chargeable l).mpr fun n => ⟨n, by simpa [served, hr] using prop n⟩

theorem finite_justice_refutes : RefutedBy
    (fun l => Proportional l ∧ ¬ InfiniteGuiltWeight l ∧ ¬ UnendingPerpetualRebellion l) ECT :=
  fun _ h e => (ect_requires_basis h.1 e).elim h.2.1 h.2.2

theorem collection_forces_ect {l : Ledger} (collect : FullCollection l) (h : UnboundedBasis l) :
    ECT l := by
  apply (ect_iff_no_release l).mpr
  cases hr : l.release with
  | none => rfl
  | some r =>
    obtain ⟨t, ht⟩ := collect (r + 1) ((basis_iff_chargeable l).mp h _)
    have bound : served l t ≤ r := by simp [served, hr]
    omega

def account (initial release : Option ℕ) : Ledger :=
  ⟨initial, fun _ => 0, monotone_const, release⟩

def renewedAccount : Ledger := ⟨some 0, id, monotone_id, none⟩

theorem unlimited_account : Proportional (account none none) ∧ FullCollection (account none none) :=
  ⟨fun _ => trivial, fun n _ => ⟨n, le_rfl⟩⟩

theorem finite_account (k : ℕ) :
    Proportional (account (some k) (some k)) ∧ FullCollection (account (some k) (some k)) := by
  constructor
  · intro t
    exact min_le_right t k
  · rintro n ⟨_, hn⟩
    exact ⟨k, by simpa [ChargeableAt, served, account] using hn⟩

theorem renewed_account : Proportional renewedAccount ∧ FullCollection renewedAccount ∧
    ¬ InfiniteGuiltWeight renewedAccount ∧ UnendingPerpetualRebellion renewedAccount ∧
    ECT renewedAccount := by
  exact ⟨fun t => by simp [ChargeableAt, served, renewedAccount], fun n _ => ⟨n, le_rfl⟩,
    by simp [InfiniteGuiltWeight, renewedAccount], fun b => ⟨b + 1, Nat.lt_succ_self b⟩,
    fun _ => trivial⟩

theorem unbounded_basis_exact : ExactHinge (fun l => Proportional l ∧ FullCollection l)
    ECT UnboundedBasis := by
  apply exactHinge_iff.mpr
  exact ⟨⟨⟨account none none, unlimited_account, fun _ => trivial⟩,
    ⟨account (some 2) (some 2), finite_account 2, fun e => (lt_irrefl 2) (e 2)⟩⟩,
    fun _ c => ⟨collection_forces_ect c.2, ect_requires_basis c.1⟩⟩

/-- An infinite assessment can be remitted. Dropping proportionality also changes the verdict. -/
theorem remission_countermodel :
    ∃ l, Proportional l ∧ InfiniteGuiltWeight l ∧ ¬ ECT l :=
  ⟨account none (some 1), fun _ => trivial, rfl, fun e => (lt_irrefl 1) (e 1)⟩

theorem uncapped_countermodel :
    ∃ l, ¬ InfiniteGuiltWeight l ∧ ¬ UnendingPerpetualRebellion l ∧ ECT l := by
  refine ⟨account (some 1) none, by simp [InfiniteGuiltWeight, account], ?_, fun _ => trivial⟩
  rintro h
  obtain ⟨t, ht⟩ := h 0
  exact (lt_irrefl 0) ht

theorem proportionality_alone_has_no_exact_hinge : ¬ ExactHinge Proportional ECT UnboundedBasis := by
  intro h
  obtain ⟨l, hp, hi, released⟩ := remission_countermodel
  exact released (h.2.1 l ⟨hp, Or.inl hi⟩)

theorem finite_justice_consistent : ∃ l, Proportional l ∧ ¬ InfiniteGuiltWeight l ∧
    ¬ UnendingPerpetualRebellion l := by
  refine ⟨account (some 2) (some 2), (finite_account 2).1, by simp [InfiniteGuiltWeight, account], ?_⟩
  intro h
  obtain ⟨_, ht⟩ := h 0
  exact (lt_irrefl 0) ht

def delayedAssessment : Ledger where
  initialCeiling := some 0
  newLiability t := if 100 ≤ t then 4 else 0
  accrues := by
    intro s t h
    dsimp only
    split_ifs <;> omega
  release := some 4

/-- Collection succeeds in total, but at release four units have been served against zero. -/
theorem delayed_assessment_regression :
    FullCollection delayedAssessment ∧ served delayedAssessment 4 = 4 ∧
    ChargeableAt delayedAssessment 100 4 ∧ ¬ ChargeableAt delayedAssessment 4 4 ∧
    ¬ Proportional delayedAssessment := by
  have unpaid : ¬ ChargeableAt delayedAssessment 4 4 := by change ¬ 4 ≤ 0; decide
  refine ⟨?_, rfl, le_rfl, unpaid, fun hp => unpaid (hp 4)⟩
  rintro n ⟨t, ht⟩
  refine ⟨4, ?_⟩
  change n ≤ 4
  simp only [ChargeableAt, delayedAssessment, Nat.zero_add] at ht
  split at ht <;> omega

end PunitiveJustice

namespace Finality

open PunitiveJustice

inductive Endpoint | unsettled | communion (epoch : ℕ) | cessation (epoch : ℕ)
  deriving DecidableEq

open DDF.Foundations.AgencyChoiceAndIncentives (Agreement)

inductive Response | assent | decline | seal deriving DecidableEq
inductive Consequence | reconciliation | reconsideration | permanentClosure deriving DecidableEq

def Response.effect : Response → Consequence
  | .assent => .reconciliation
  | .decline => .reconsideration
  | .seal => .permanentClosure

def Response.alternative : Response → Response
  | .assent => .decline
  | .decline | .seal => .assent

/-- An absent entry is silence. A decline leaves the invitation open. A seal is an
explicit decision to close it permanently. Terms concern authorization of the recorded act. -/
structure Life where
  invited : ℕ → Bool
  response : ℕ → Option Response
  terms : ℕ → Response → Agreement Consequence Response
  endpoint : Endpoint
  ledger : Ledger

def Restored (l : Life) : Prop := ∃ t, l.endpoint = .communion t
def Terminated (l : Life) : Prop := ∃ t, l.endpoint = .cessation t
def SettledBy (l : Life) (u : ℕ) : Prop :=
  ∃ t ≤ u, l.endpoint = .communion t ∨ l.endpoint = .cessation t

/-- Assent can coincide with communion. Cessation closes the epoch before any invitation. -/
def OpenAt (l : Life) (t : ℕ) : Prop :=
  match l.endpoint with
  | .unsettled => True
  | .communion u => t ≤ u
  | .cessation u => t < u

def Opportunity (l : Life) (t : ℕ) : Prop := OpenAt l t ∧ l.invited t = true

def FreeChoiceAt (l : Life) (t : ℕ) (r : Response) : Prop :=
  Opportunity l t ∧ l.response t = some r ∧ (l.terms t r).Free ∧
    r.effect ∈ (l.terms t r).material ∩ (l.terms t r).facts ∧
    r.alternative ∈ (l.terms t r).exits ∩ (l.terms t r).usable

theorem seal_discloses_permanence {l : Life} {t : ℕ} (h : FreeChoiceAt l t .seal) :
    Consequence.permanentClosure ∈ (l.terms t .seal).disclosed :=
  h.2.2.1.complete h.2.2.2.1

def Sealed (l : Life) : Prop :=
  ∃ s, FreeChoiceAt l s .seal ∧ ∀ t, s < t → l.response t = none

structure MoralLaws (l : Life) : Prop where
  justice : Proportional l.ledger
  release : ∀ t, SettledBy l t → ¬ PunishedAt l.ledger t
  goodEnd : ∃ t, SettledBy l t
  grace : ∀ t, OpenAt l t → l.invited t = true
  voluntary : ∀ t r, l.response t = some r → FreeChoiceAt l t r
  binding : ∀ t r, l.response t = some r → r ≠ .decline → ∀ u, t < u → l.response u = none
  freedom : ∀ t, l.endpoint = .communion t → ∃ s ≤ t, l.response s = some .assent
  restoration : ∀ s, FreeChoiceAt l s .assent → ∃ t ≥ s, l.endpoint = .communion t
  selfClosure : ∀ t, l.endpoint = .cessation t → ∃ s < t, l.response s = some .seal

/-- A world specifies its possible personal histories and may be infinite. Every
population quantifier below ranges over precisely these histories. -/
structure Shared (world : Set Life) : Prop where
  laws : ∀ l ∈ world, MoralLaws l
  earlyYes : ∃ l ∈ world, FreeChoiceAt l 0 .assent
  canDecline : ∃ l ∈ world, FreeChoiceAt l 0 .decline

def ConditionalTermination (w : Set Life) : Prop := ∃ l ∈ w, Terminated l
def UniversalRestoration (w : Set Life) : Prop := ∀ l ∈ w, Restored l
def IrrevocableSelfSealedRefusalPossible (w : Set Life) : Prop := ∃ l ∈ w, Sealed l
def AllEventuallyAssent (w : Set Life) : Prop := ∀ l ∈ w, ∃ s, FreeChoiceAt l s .assent

theorem good_end_refutes_ect : RefutedBy MoralLaws (fun l => ECT l.ledger) := by
  intro l h e
  obtain ⟨t, settled⟩ := h.goodEnd
  exact h.release t settled (e t)

theorem yield_iff_restored {l : Life} (h : MoralLaws l) :
    (∃ s, FreeChoiceAt l s .assent) ↔ Restored l := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, _, ht⟩ := h.restoration s hs
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    obtain ⟨s, _, hs⟩ := h.freedom t ht
    exact ⟨s, h.voluntary s .assent hs⟩

theorem sealed_excludes_assent {l : Life} (h : MoralLaws l) (sealed : Sealed l) :
    ¬ ∃ t, FreeChoiceAt l t .assent := by
  obtain ⟨s, choice, closed⟩ := sealed
  rintro ⟨t, yes⟩
  have hs := choice.2.1
  have ht := yes.2.1
  rcases lt_trichotomy t s with before | same | after
  · rw [h.binding t .assent ht (by decide) s before] at hs
    cases hs
  · subst t
    rw [hs] at ht
    cases ht
  · rw [closed t after] at ht
    cases ht

theorem sealed_iff_terminated {l : Life} (h : MoralLaws l) : Sealed l ↔ Terminated l := by
  constructor
  · intro sealed
    obtain ⟨_, t, _, ends | ends⟩ := h.goodEnd
    · exact False.elim (sealed_excludes_assent h sealed ((yield_iff_restored h).mpr ⟨t, ends⟩))
    · exact ⟨t, ends⟩
  · rintro ⟨t, ends⟩
    obtain ⟨s, _, entry⟩ := h.selfClosure t ends
    exact ⟨s, h.voluntary s .seal entry, h.binding s .seal entry (by decide)⟩

theorem immediate_cessation_excluded {l : Life} (ended : l.endpoint = .cessation 0) :
    ¬ Sealed l ∧ ¬ MoralLaws l := by
  constructor
  · rintro ⟨s, choice, _⟩
    have window := choice.1.1
    simp [OpenAt, ended] at window
  · intro h
    obtain ⟨s, hs, _⟩ := h.selfClosure 0 ended
    exact Nat.not_lt_zero s hs

theorem ci_iff {w : Set Life} (h : Shared w) :
    IrrevocableSelfSealedRefusalPossible w ↔ ConditionalTermination w :=
  ⟨fun ⟨l, hl, hs⟩ => ⟨l, hl, (sealed_iff_terminated (h.laws l hl)).mp hs⟩,
   fun ⟨l, hl, ht⟩ => ⟨l, hl, (sealed_iff_terminated (h.laws l hl)).mpr ht⟩⟩

theorem ur_iff {w : Set Life} (h : Shared w) : AllEventuallyAssent w ↔ UniversalRestoration w :=
  ⟨fun yields l hl => (yield_iff_restored (h.laws l hl)).mp (yields l hl),
   fun restored l hl => (yield_iff_restored (h.laws l hl)).mpr (restored l hl)⟩

/-- Endpoint exhaustiveness alone partitions a settled population. -/
theorem remaining_finalities_partition {w : Set Life}
    (settled : ∀ l ∈ w, ∃ t, SettledBy l t) :
    (ConditionalTermination w ∨ UniversalRestoration w) ∧
      ¬ (ConditionalTermination w ∧ UniversalRestoration w) := by
  constructor
  · by_cases ends : ConditionalTermination w
    · exact Or.inl ends
    · refine Or.inr fun l hl => ?_
      obtain ⟨_, t, _, yes | no⟩ := settled l hl
      · exact ⟨t, yes⟩
      · exact False.elim (ends ⟨l, hl, t, no⟩)
  · rintro ⟨⟨l, hl, t, ends⟩, restored⟩
    obtain ⟨_, yes⟩ := restored l hl
    simp [ends] at yes

theorem one_hinge {w : Set Life} (h : Shared w) :
    ¬ IrrevocableSelfSealedRefusalPossible w ↔ AllEventuallyAssent w := by
  rw [ci_iff h, ur_iff h]
  have p := remaining_finalities_partition (fun l hl => (h.laws l hl).goodEnd)
  exact ⟨fun no => p.1.resolve_left no, fun all ends => p.2 ⟨ends, all⟩⟩

/-- Until the chosen epoch each invitation receives a revisable decline. -/
def responses (s : ℕ) (finalChoice : Response) (t : ℕ) : Option Response :=
  if t < s then some .decline else if t = s then some finalChoice else none

def disclosedTerms (entry : Option Response) (r : Response) : Agreement Consequence Response where
  facts := {r.effect}
  material := {r.effect}
  disclosed := {r.effect}
  understood := True
  assented := entry = some r
  exits := {r.alternative}
  usable := {r.alternative}
  reprisals := ∅

def itinerary (s : ℕ) (r : Response) (endAt : Endpoint) (accounting : Ledger) : Life :=
  ⟨fun _ => true, responses s r, fun t => disclosedTerms (responses s r t), endAt, accounting⟩

def accepts (s : ℕ) : Life :=
  itinerary s .assent (.communion s) (account (some s) (some s))

def declines : Life :=
  itinerary 1 .seal (.cessation 2) (account (some 2) (some 2))

private theorem response_time {s t : ℕ} {r k : Response} (entry : responses s r t = some k) :
    t < s ∧ k = .decline ∨ t = s ∧ k = r := by
  unfold responses at entry
  split at entry <;> rename_i earlier
  · exact Or.inl ⟨earlier, (Option.some.inj entry).symm⟩
  · split at entry
    · exact Or.inr ⟨by assumption, (Option.some.inj entry).symm⟩
    · cases entry

private theorem itinerary_binding {s t : ℕ} {r k : Response} (entry : responses s r t = some k)
    (binding : k ≠ .decline) (u : ℕ) (later : t < u) : responses s r u = none := by
  rcases response_time entry with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact False.elim (binding rfl)
  · simp [responses, Nat.not_lt_of_ge later.le, Nat.ne_of_gt later]

private theorem itinerary_choice {s t : ℕ} {r k : Response} {e : Endpoint} {a : Ledger}
    (window : OpenAt (itinerary s r e a) t) (entry : responses s r t = some k) :
    FreeChoiceAt (itinerary s r e a) t k := by
  refine ⟨⟨window, rfl⟩, entry, ⟨entry, trivial, Set.Subset.rfl, Set.inter_subset_right,
    ⟨k.alternative, rfl, rfl⟩, Set.disjoint_empty _⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem accepts_laws (s : ℕ) : MoralLaws (accepts s) := by
  refine ⟨(finite_account s).1, ?_, ⟨s, s, le_rfl, Or.inl rfl⟩, fun _ _ => rfl, ?_,
    fun _ _ => itinerary_binding, ?_, ?_, ?_⟩
  · rintro t ⟨u, hu, he | he⟩
    · cases he
      exact Nat.not_lt.mpr hu
    · cases he
  · intro t k entry
    apply itinerary_choice _ entry
    rcases response_time entry with ⟨lt, _⟩ | ⟨eq, _⟩
    · exact lt.le
    · exact eq.le
  · rintro t ht
    cases ht
    exact ⟨s, le_rfl, by simp [accepts, itinerary, responses]⟩
  · intro t choice
    exact ⟨s, choice.1.1, rfl⟩
  · intro t impossible
    cases impossible

theorem declines_laws : MoralLaws declines := by
  refine ⟨(finite_account 2).1, ?_, ⟨2, 2, le_rfl, Or.inr rfl⟩, fun _ _ => rfl, ?_,
    fun _ _ => itinerary_binding, ?_, ?_, ?_⟩
  · rintro t ⟨u, hu, he | he⟩
    · cases he
    · cases he
      exact Nat.not_lt.mpr hu
  · intro t k entry
    apply itinerary_choice _ entry
    change t < 2
    rcases response_time entry with ⟨lt, _⟩ | ⟨eq, _⟩ <;> omega
  · intro t impossible
    cases impossible
  · intro t choice
    rcases response_time choice.2.1 with ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq
  · intro t ends
    cases ends
    exact ⟨1, by decide, rfl⟩

def yieldingWorld : Set Life := Set.range accepts
def refusalWorld : Set Life := insert declines yieldingWorld

theorem yielding_shared : Shared yieldingWorld := by
  refine ⟨?_, ⟨accepts 0, ⟨0, rfl⟩, (accepts_laws 0).voluntary _ _ rfl⟩,
    ⟨accepts 2, ⟨2, rfl⟩, (accepts_laws 2).voluntary _ _ rfl⟩⟩
  rintro _ ⟨s, rfl⟩
  exact accepts_laws s

theorem refusal_shared : Shared refusalWorld := by
  refine ⟨?_, ?_, ⟨declines, Set.mem_insert _ _, declines_laws.voluntary _ _ rfl⟩⟩
  · rintro l (rfl | hl)
    · exact declines_laws
    · exact yielding_shared.laws l hl
  · obtain ⟨l, hl, yes⟩ := yielding_shared.earlyYes
    exact ⟨l, Set.mem_insert_of_mem _ hl, yes⟩

theorem yielding_restores : UniversalRestoration yieldingWorld := by
  rintro _ ⟨s, rfl⟩
  exact ⟨s, rfl⟩

theorem refusal_terminates : ConditionalTermination refusalWorld :=
  ⟨declines, Set.mem_insert _ _, 2, rfl⟩

theorem conditional_termination_exact :
    ExactHinge Shared ConditionalTermination IrrevocableSelfSealedRefusalPossible := by
  apply exactHinge_iff.mpr
  refine ⟨⟨⟨refusalWorld, refusal_shared, refusal_terminates⟩, ⟨yieldingWorld, yielding_shared,
    ?_⟩⟩, fun _ => ci_iff⟩
  exact fun ends => (remaining_finalities_partition
    (fun l hl => (yielding_shared.laws l hl).goodEnd)).2 ⟨ends, yielding_restores⟩

theorem universal_restoration_exact :
    ExactHinge Shared UniversalRestoration AllEventuallyAssent := by
  apply exactHinge_iff.mpr
  refine ⟨⟨⟨yieldingWorld, yielding_shared, yielding_restores⟩, ⟨refusalWorld, refusal_shared,
    ?_⟩⟩, fun _ => ur_iff⟩
  exact fun all => (remaining_finalities_partition
    (fun l hl => (refusal_shared.laws l hl).goodEnd)).2 ⟨refusal_terminates, all⟩

theorem shared_core_refutes_ect : RefutedBy Shared (fun w => ∃ l ∈ w, ECT l.ledger) := by
  rintro w h ⟨l, hl, he⟩
  exact good_end_refutes_ect l (h.laws l hl) he

theorem remitted_life : ∃ l, MoralLaws l ∧ InfiniteGuiltWeight l.ledger ∧ Restored l := by
  let l := { accepts 1 with ledger := account none (some 1) }
  have h := accepts_laws 1
  exact ⟨l, { h with justice := fun _ => trivial }, rfl, ⟨1, rfl⟩⟩

end Finality

namespace Landau

open DDF.Foundations.DynamicalSystemsAndControl
export DDF.Foundations.DynamicalSystemsAndControl (V)

theorem potential_derivative (h x : ℝ) : HasDerivAt (V h) (x ^ 3 - x - h) x := hasDerivAt_V h x

theorem stationary_wells : deriv (V 0) 1 = 0 ∧ deriv (V 0) (-1) = 0 := by
  simpa using (slope_at_zero_field_wells 0).symm

theorem square_gap (x : ℝ) : V 0 x - V 0 1 = (x ^ 2 - 1) ^ 2 / 4 := by
  linarith only [zero_field_energy_gap x, zero_field_global_minima.2.1]

theorem global_wells (x : ℝ) :
    V 0 1 ≤ V 0 x ∧ (V 0 x = V 0 1 ↔ x = 1 ∨ x = -1) := by
  simpa [V] using (landau_double_well (r := -1) (u := 1) (by norm_num) (by norm_num) x)

/-- Energies at the two original reference positions in the applied field. -/
def RightLower (h : ℝ) : Prop := V h 1 < V h (-1)

theorem reflection_gap (h x : ℝ) : V h (-x) - V h x = 2 * h * x := reflected_energy_gap h x

theorem signed_bias_iff (h : ℝ) : 0 < h ↔ RightLower h := (field_bias_iff zero_lt_one h).symm

theorem zero_field_refutes : RefutedBy (fun h : ℝ => h = 0) RightLower := by
  rintro h rfl lower
  exact (lt_irrefl 0) ((signed_bias_iff 0).mpr lower)

theorem residual_bias_exact : ExactHinge (fun _ : ℝ => True) RightLower (0 < ·) := by
  apply exactHinge_iff.mpr
  exact ⟨⟨⟨1, trivial, (signed_bias_iff 1).mp (by norm_num)⟩,
    ⟨-1, trivial, fun h => (by norm_num : ¬ (0 : ℝ) < -1) ((signed_bias_iff _).mpr h)⟩⟩,
    fun h _ => signed_bias_iff h⟩

/-- Only the directed odd part of an added potential contributes to the reflected energy gap. -/
theorem perturbed_gap (h x : ℝ) (extra : ℝ → ℝ) :
    V h x + extra x < V h (-x) + extra (-x) ↔ 0 < 2 * h * x + extra (-x) - extra x := by
  constructor <;> intro ht <;> linarith [reflection_gap h x]

theorem asymmetric_term_exact : ExactHinge (fun _ : ℝ → ℝ => True)
    (fun extra => V 0 1 + extra 1 < V 0 (-1) + extra (-1))
    (fun extra => extra 1 < extra (-1)) := by
  apply exactHinge_iff.mpr
  refine ⟨⟨⟨fun x => -x, trivial, by norm_num [V, freeEnergy]⟩,
    ⟨fun _ => 0, trivial, by norm_num [V, freeEnergy]⟩⟩, ?_⟩
  intro extra _
  norm_num [V, freeEnergy]

end Landau

namespace AnimalRenewal

/-- Here Creature ranges over the particular injured sentient individuals. A seat or benefit
entry has an arbitrary identifier and serial number. Its occupant or beneficiary is separate. -/
structure Plan (Creature : Type*) where
  habitat : ℕ
  injury : Creature → ℕ
  speciesCredit : Creature → ℕ → ℕ
  beneficiary : Creature × ℕ → Option Creature
  originalIndividual : Creature × ℕ → Option Creature
  seatForBenefit : Creature × ℕ → Creature × ℕ
  careForSeat : Creature × ℕ → Creature × ℕ

variable {Creature : Type*}

structure CreationGoodness (p : Plan Creature) : Prop where
  renewal : 0 < p.habitat
  nonfungible : ∀ a biomass, p.speciesCredit a biomass < p.injury a

def IndividualRestoration (p : Plan Creature) : Prop :=
  ∀ a, ∃ s, p.originalIndividual s = some a
def EveryCreaturePersonallyAddressed (p : Plan Creature) : Prop :=
  ∀ a, ∃ b, p.beneficiary b = some a

/-- A named benefit has to reach its own subject. Each returning injured subject receives
credited care. The seat and the care entry may have different indices. -/
structure RegisterCorrespondence (p : Plan Creature) : Prop where
  delivery : ∀ b a, p.beneficiary b = some a → p.originalIndividual (p.seatForBenefit b) = some a
  aftercare : ∀ s a, p.originalIndividual s = some a → p.beneficiary (p.careForSeat s) = some a

structure AccountableRenewal (p : Plan Creature) : Prop
    extends CreationGoodness p, RegisterCorrespondence p

def register (individual : Bool) (s : Creature × ℕ) : Option Creature :=
  if individual then some s.1 else none

def plan (named returned : Bool) : Plan Creature :=
  ⟨10, fun _ => 3, fun _ _ => 0, register named, register returned, id, id⟩

theorem plan_good (a b : Bool) : CreationGoodness (plan (Creature := Creature) a b) :=
  ⟨by change 0 < 10; decide, fun _ _ => by change 0 < 3; decide⟩

theorem matched_plan (b : Bool) : AccountableRenewal (plan (Creature := Creature) b b) :=
  ⟨plan_good b b, ⟨fun _ _ h => h, fun _ _ h => h⟩⟩

theorem restoration_witness : IndividualRestoration (plan (Creature := Creature) true true) :=
  fun a => ⟨(a, 0), rfl⟩

theorem ecosystem_witness (a : Creature) (named : Bool) :
    ¬ IndividualRestoration (plan (Creature := Creature) named false) := by
  intro h
  obtain ⟨s, hs⟩ := h a
  cases hs

theorem creation_leaves_restoration_open (a : Creature) :
    Underdetermined (CreationGoodness (Creature := Creature)) IndividualRestoration :=
  ⟨⟨plan true true, plan_good .., restoration_witness⟩,
   ⟨plan false false, plan_good .., ecosystem_witness a _⟩⟩

theorem personal_address_iff {p : Plan Creature} (h : RegisterCorrespondence p) :
    EveryCreaturePersonallyAddressed p ↔ IndividualRestoration p := by
  constructor
  · intro addressed animal
    obtain ⟨b, hb⟩ := addressed animal
    exact ⟨_, h.delivery b animal hb⟩
  · intro returned animal
    obtain ⟨s, hs⟩ := returned animal
    exact ⟨_, h.aftercare s animal hs⟩

/-- One injured subject receives the benefit at serial 1 and occupies the seat at serial 0. -/
def partialPlan (recipient : Creature) : Plan Creature :=
  { plan true true with
    beneficiary := fun b => if b.2 = 1 then some recipient else none
    originalIndividual := fun s => if s.2 = 0 then some recipient else none
    seatForBenefit := fun b => (b.1, 0)
    careForSeat := fun s => (s.1, 1) }

theorem partial_plan_accounted (a : Creature) : AccountableRenewal (partialPlan a) := by
  have good := plan_good (Creature := Creature) true true
  refine ⟨⟨good.renewal, good.nonfungible⟩, ⟨?_, ?_⟩⟩
  · intro b subject entry
    simp [partialPlan] at entry ⊢
    exact entry.2
  · intro s subject entry
    simp [partialPlan] at entry ⊢
    exact entry.2

theorem partial_coverage {a b : Creature} (distinct : a ≠ b) :
    (partialPlan a).beneficiary (a, 1) = some a ∧
    (partialPlan a).originalIndividual (a, 0) = some a ∧ ¬ IndividualRestoration (partialPlan a) := by
  refine ⟨rfl, rfl, fun restored => ?_⟩
  obtain ⟨s, seat⟩ := restored b
  change (if s.2 = 0 then some a else none) = some b at seat
  split at seat
  · exact distinct (Option.some.inj seat)
  · cases seat

theorem personal_address_exact {a b : Creature} (distinct : a ≠ b) :
    ExactHinge (AccountableRenewal (Creature := Creature))
      IndividualRestoration EveryCreaturePersonallyAddressed := by
  apply exactHinge_iff.mpr
  exact ⟨⟨⟨plan true true, matched_plan _, restoration_witness⟩,
    ⟨partialPlan a, partial_plan_accounted a, (partial_coverage distinct).2.2⟩⟩,
    fun _ h => personal_address_iff h.toRegisterCorrespondence⟩

theorem unfulfilled_plan (a : Creature) : ∃ p : Plan Creature,
    CreationGoodness p ∧ EveryCreaturePersonallyAddressed p ∧ ¬ IndividualRestoration p :=
  ⟨plan true false, plan_good .., restoration_witness, ecosystem_witness a _⟩

theorem intention_alone_is_insufficient (a : Creature) : ¬ ExactHinge
    (CreationGoodness (Creature := Creature)) IndividualRestoration EveryCreaturePersonallyAddressed := by
  intro h
  obtain ⟨p, good, named, absent⟩ := unfulfilled_plan a
  exact absent (h.2.1 p ⟨good, named⟩)

end AnimalRenewal

namespace Persistence

/-- Phases belong to one subject. The silent phase supplies a baseline with no neural
or conscious episode. The first postmortem phase precedes the common renewed phase. -/
inductive Phase | earthly | silent | firstBeyond | renewed deriving DecidableEq

structure History where
  mental : Phase → Option Bool
  neural : Phase → Option Bool
  embodied : Phase → Bool

structure Core (h : History) : Prop where
  neuralPhysical : ∀ e k, h.neural e = some k → h.embodied e = true
  earthly : ∃ k, h.mental .earthly = some k ∧ h.neural .earthly = some k
  silent : h.mental .silent = none ∧ h.neural .silent = none
  firstAware : ∃ k, h.mental .firstBeyond = some k
  renewed : ∃ k, h.mental .renewed = some k ∧ h.neural .renewed = some k

def StrictTypeIdentity (h : History) : Prop :=
  ∃ f : Bool ↪ Bool, ∀ e k, h.mental e = some k ↔ h.neural e = some (f k)
def ConsciousIntermediate (h : History) : Prop :=
  (∃ k, h.mental .firstBeyond = some k) ∧ h.embodied .firstBeyond = false
/-- Points range over all histories in a hypothesis and all phases of each history. -/
abbrev Sample (histories : Set History) := histories × Phase

def neuralAt {histories : Set History} (p : Sample histories) := p.1.val.neural p.2
def mentalAt {histories : Set History} (p : Sample histories) := p.1.val.mental p.2

def Supervenience (histories : Set History) : Prop :=
  ∀ x y : Sample histories, neuralAt x = neuralAt y → mentalAt x = mentalAt y

def AdmissibleClass (histories : Set History) : Prop :=
  histories.Nonempty ∧ ∀ h ∈ histories, Core h

/-- One neural readout serves every phase of every history in the class. -/
theorem neural_readout_iff (histories : Set History) :
    (∃ readout : Set.range (neuralAt (histories := histories)) → Option Bool,
      ∀ p : Sample histories, readout (Set.rangeFactorization neuralAt p) = mentalAt p) ↔
    Supervenience histories :=
  DDF.Foundations.ModalAndOntology.readout_exists_iff neuralAt mentalAt

def ImmediateEmbodiment (h : History) : Prop := h.embodied .firstBeyond = true

theorem identity_with_nonphysical_refuted :
    RefutedBy Core (fun h => StrictTypeIdentity h ∧ ConsciousIntermediate h) := by
  rintro h core ⟨⟨f, types⟩, ⟨k, awareness⟩, absent⟩
  have physical := core.neuralPhysical _ _ ((types _ k).mp awareness)
  simp [absent] at physical

def experience : Phase → Option Bool
  | .silent => none
  | _ => some true

def signal (immediate : Bool) : Phase → Option Bool
  | .silent => none
  | .firstBeyond => if immediate then some true else none
  | _ => some true

def journey (immediate : Bool) : History :=
  ⟨experience, signal immediate, fun e => (signal immediate e).isSome⟩

theorem journey_core (b : Bool) : Core (journey b) := by
  refine ⟨?_, ⟨true, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨true, rfl⟩, ⟨true, rfl, rfl⟩⟩
  intro e k h
  change (signal b e).isSome = true
  change signal b e = some k at h
  rw [h]
  rfl

theorem embodied_identity : StrictTypeIdentity (journey true) := by
  refine ⟨Function.Embedding.refl _, ?_⟩
  intro e k
  cases e <;> rfl

theorem intermediate_possible : ConsciousIntermediate (journey false) := ⟨⟨true, rfl⟩, rfl⟩

/-- The histories have identical neural and bodily traces. Only the interpretation
of the distinctive first postmortem signal varies. -/
def variantSignal : Phase → Option Bool
  | .silent => none
  | .firstBeyond => some false
  | _ => some true

def variant (kind : Bool) : History :=
  ⟨fun p => (variantSignal p).map (· || kind), variantSignal, fun p => (variantSignal p).isSome⟩

theorem variant_core (kind : Bool) : Core (variant kind) := by
  refine ⟨?_, ⟨true, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨kind, rfl⟩, ⟨true, rfl, rfl⟩⟩
  intro e k entry
  change variantSignal e = some k at entry
  change (variantSignal e).isSome = true
  rw [entry]
  rfl

theorem variant_internally_consistent (k : Bool) (e f : Phase)
    (same : (variant k).neural e = (variant k).neural f) :
    (variant k).mental e = (variant k).mental f :=
  congrArg (Option.map (· || k)) same

theorem duplicate_histories_refute : ¬ Supervenience (Set.range variant) := by
  intro sv
  have diff := sv (⟨variant false, ⟨false, rfl⟩⟩, .firstBeyond)
    (⟨variant true, ⟨true, rfl⟩⟩, .firstBeyond) rfl
  cases diff

def identityClass : Set History := {h | Core h ∧ h.mental = h.neural}

theorem embodied_class_has_distinct_histories :
    journey true ∈ identityClass ∧ variant false ∈ identityClass ∧ journey true ≠ variant false := by
  refine ⟨⟨journey_core _, ?_⟩, ⟨variant_core _, ?_⟩, ?_⟩
  · funext e
    cases e <;> rfl
  · funext e
    cases e <;> rfl
  · intro eqn
    have diff := congrArg (fun h : History => h.neural .firstBeyond) eqn
    cases diff

theorem supervenience_open : Underdetermined AdmissibleClass Supervenience := by
  refine ⟨⟨identityClass, ⟨⟨journey true, embodied_class_has_distinct_histories.1⟩,
    fun _ h => h.1⟩, ?_⟩, ⟨Set.range variant, ⟨⟨variant false, false, rfl⟩, ?_⟩,
    duplicate_histories_refute⟩⟩
  · intro x y same
    exact (congrFun x.1.property.2 x.2).trans (same.trans (congrFun y.1.property.2 y.2).symm)
  · rintro _ ⟨k, rfl⟩
    exact variant_core k

theorem immediate_embodiment_open : Underdetermined Core ImmediateEmbodiment :=
  ⟨⟨journey true, journey_core _, rfl⟩, ⟨journey false, journey_core _, Bool.noConfusion⟩⟩

end Persistence

namespace EncounterTiming

inductive Route | immediate | intermediate deriving DecidableEq

/-- Dates use a common clock. The encounter may accompany immediate reconstitution
or occur during a conscious interval extending through bodily renewal. -/
structure Frame where
  death : ℕ
  renewal : ℕ
  permits : Route → Prop

structure Neutral (f : Frame) : Prop where
  interval : f.death < f.renewal
  immediate : f.permits .immediate
  intermediate : f.permits .intermediate

def Admissible (f : Frame) (r : Route) (t : ℕ) : Prop :=
  f.permits r ∧ match r with
  | .immediate => t = f.death
  | .intermediate => f.death ≤ t ∧ t ≤ f.renewal

def Fixed (f : Frame) : Prop :=
  ∃ t, (∃ r, Admissible f r t) ∧ ∀ r u, Admissible f r u → u = t

theorem no_route_not_fixed (death renewal : ℕ) :
    ¬ Fixed ⟨death, renewal, fun _ => False⟩ := fun ⟨_, ⟨_, hr⟩, _⟩ => hr.1
def OpenTiming (f : Frame) : Prop := ∃ r s t u, Admissible f r t ∧ Admissible f s u ∧ t ≠ u

theorem open_timing_forced : ForcedBy Neutral OpenTiming := by
  intro f h
  exact ⟨.immediate, .intermediate, f.death, f.renewal, ⟨h.immediate, rfl⟩,
    ⟨h.intermediate, h.interval.le, le_rfl⟩, h.interval.ne⟩

theorem fixed_timestamp_refuted : RefutedBy Neutral Fixed := by
  intro f h fixed
  obtain ⟨r, s, t, u, ht, hu, diff⟩ := open_timing_forced f h
  obtain ⟨v, _, only⟩ := fixed
  exact diff ((only r t ht).trans (only s u hu).symm)

theorem neutral_example : Neutral ⟨3, 8, fun _ => True⟩ := ⟨by decide, trivial, trivial⟩

/-- Even one fixed route can permit several dates. -/
theorem intermediate_route_still_open : OpenTiming ⟨3, 8, fun r => r = .intermediate⟩ :=
  ⟨.intermediate, .intermediate, 3, 8, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, by decide⟩

theorem same_date_both_routes {f : Frame} (h : Neutral f) :
    Admissible f .immediate f.death ∧ Admissible f .intermediate f.death :=
  ⟨⟨h.immediate, rfl⟩, ⟨h.intermediate, le_rfl, h.interval.le⟩⟩

theorem same_tick_countermodel : ∃ f, (∀ r, ∃ t, Admissible f r t) ∧ Fixed f := by
  let f : Frame := ⟨3, 3, fun _ => True⟩
  refine ⟨f, ?_, ⟨3, ⟨.immediate, trivial, rfl⟩, ?_⟩⟩
  · intro r
    cases r
    · exact ⟨3, trivial, rfl⟩
    · exact ⟨3, trivial, le_rfl, le_rfl⟩
  · intro r u h
    cases r with
    | immediate => exact h.2
    | intermediate => exact le_antisymm h.2.2 h.2.1

end EncounterTiming

namespace Safeguarding

inductive Setting | household | institution deriving DecidableEq
inductive Contact | urgentHelp | trustedAdvocate deriving DecidableEq
inductive Device | handset | deskPhone deriving DecidableEq
inductive Actor | designated | visitor deriving DecidableEq
inductive Act | forwardDisclosure | requestHelp deriving DecidableEq
inductive Code | deliver | holdForReview deriving DecidableEq

/-- A device can pass separate tests for several contacts. Routing and access
are actor-specific, so a successful test alone need not deliver a request. -/
structure Network where
  enabled : Device → Bool
  carries : Device → Contact → Bool
  accessible : Actor → Device → Bool
  route : Actor → Contact → Option Device
  dispatch : Device → Contact → Bool

def Network.request (n : Network) (released : Bool) (a : Actor) (c : Contact) : Bool :=
  match n.route a c with
  | none => false
  | some d => released && n.accessible a d && n.enabled d && n.carries d c && n.dispatch d c

structure Policy where
  setting : Setting
  protectedContact : Contact → Prop
  before : Network
  after : Network
  priorRelease : Actor → Bool
  mandate : Actor → Act → Bool
  code : Actor → Act → Code
  releases : Code → Bool

def Reachable (n : Network) (c : Contact) : Prop :=
  ∃ d, n.enabled d = true ∧ n.carries d c = true

def Delivered (p : Policy) (a : Actor) (c : Contact) : Prop :=
  p.after.request (p.releases (p.code a .requestHelp)) a c = true

def PriorAccess (p : Policy) : Prop :=
  ∀ a c, p.protectedContact c → p.before.request (p.priorRelease a) a c = true

structure Core (p : Policy) : Prop where
  urgent : p.protectedContact .urgentHelp
  helpRelease : ∀ a, p.releases (p.code a .requestHelp) = true
  serviceTest : ∀ a c, p.protectedContact c → ∃ d, p.after.route a c = some d ∧
    p.after.accessible a d = true ∧ p.after.dispatch d c = true
  transport : ∀ d c, p.after.dispatch d c = true →
    p.after.enabled d = true ∧ p.after.carries d c = true
  designated : p.mandate .designated .forwardDisclosure = true
  visitor : p.mandate .visitor .forwardDisclosure = false
  authorizedTransfer : ∀ a, p.mandate a .forwardDisclosure = true →
    p.releases (p.code a .forwardDisclosure) = true
  confidentiality : ∀ a, p.mandate a .forwardDisclosure = false →
    p.releases (p.code a .forwardDisclosure) = false

def RemovesHelpChannel (p : Policy) : Prop :=
  ∃ a c, p.protectedContact c ∧ p.before.request (p.priorRelease a) a c = true ∧ ¬ Delivered p a c
def BlanketRemoval (p : Policy) : Prop := ∀ d, p.after.enabled d = false
def AuthorityBlind (p : Policy) : Prop := ∃ f : Act → Code, ∀ a x, p.code a x = f x

theorem help_request_delivered : ForcedBy Core (fun p =>
    ∀ a c, p.protectedContact c → Delivered p a c) := by
  intro p h a c duty
  obtain ⟨d, route, access, dispatch⟩ := h.serviceTest a c duty
  obtain ⟨enabled, carries⟩ := h.transport _ _ dispatch
  simp [Delivered, Network.request, route, h.helpRelease, access, enabled, carries, dispatch]

theorem help_continuity : ForcedBy (fun p => Core p ∧ PriorAccess p) (fun p =>
    ∀ a c, p.protectedContact c →
      p.before.request (p.priorRelease a) a c = true ∧ Delivered p a c) :=
  fun p h a c duty => ⟨h.2 a c duty, help_request_delivered p h.1 a c duty⟩

theorem emergency_reachability_forced :
    ForcedBy Core (fun p => ∀ c, p.protectedContact c → Reachable p.after c) := by
  intro p h c duty
  obtain ⟨d, _, _, dispatch⟩ := h.serviceTest .visitor c duty
  exact ⟨d, h.transport _ _ dispatch⟩

theorem help_removal_refuted : RefutedBy Core RemovesHelpChannel := by
  rintro p h ⟨a, c, duty, _, lost⟩
  exact lost (help_request_delivered p h a c duty)

theorem sole_emergency_device_forced (d : Device) (c : Contact) :
    ForcedBy (fun p => Core p ∧ p.protectedContact c ∧ ∀ e, p.after.carries e c = true → e = d)
      (fun p => p.after.enabled d = true) := by
  rintro p ⟨h, duty, sole⟩
  obtain ⟨e, active, carries⟩ := emergency_reachability_forced p h c duty
  exact sole e carries ▸ active

theorem blanket_removal_refuted : RefutedBy Core BlanketRemoval := by
  intro p h removed
  obtain ⟨d, live, _⟩ := emergency_reachability_forced p h _ h.urgent
  simp [removed d] at live

theorem authority_distinction_forced : ForcedBy Core (fun p =>
    p.code .designated .forwardDisclosure ≠ p.code .visitor .forwardDisclosure) := by
  intro p h merged
  have allow := h.authorizedTransfer _ h.designated
  have hold := h.confidentiality _ h.visitor
  rw [merged] at allow
  simp [allow] at hold

theorem authority_blind_refuted : RefutedBy Core AuthorityBlind := by
  rintro p h ⟨f, blind⟩
  exact authority_distinction_forced p h ((blind _ _).trans (blind _ _).symm)

theorem unsafe_rule_refuted :
    RefutedBy Core (fun p => RemovesHelpChannel p ∨ BlanketRemoval p ∨ AuthorityBlind p) := by
  intro p h
  exact fun bad => bad.elim (help_removal_refuted p h)
    (fun rest => rest.elim (blanket_removal_refuted p h) (authority_blind_refuted p h))

/-- Each request uses the working phone. Both contacts are served on that device. -/
def phoneService (working : Device) : Network where
  enabled d := d == working
  carries d _ := d == working
  accessible _ d := d == working
  route _ _ := some working
  dispatch d _ := d == working

def replacement (s : Setting) : Policy where
  setting := s
  protectedContact _ := True
  before := phoneService .handset
  after := phoneService .deskPhone
  priorRelease _ := true
  mandate a x := a == .designated || x == .requestHelp
  code a x := if a = .designated ∨ x = .requestHelp then .deliver else .holdForReview
  releases c := c == .deliver

theorem replacement_core (s : Setting) : Core (replacement s) := by
  refine ⟨trivial, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro a
    cases a <;> rfl
  · intro a c _
    exact ⟨.deskPhone, rfl, rfl, rfl⟩
  · exact fun _ _ hd => ⟨hd, hd⟩
  · intro a
    cases a <;> simp [replacement]
  · intro a
    cases a <;> simp [replacement]

theorem replacement_continuity (s : Setting) :
    PriorAccess (replacement s) ∧ (replacement s).after.enabled .handset = false ∧
      ∀ a c, Delivered (replacement s) a c :=
  ⟨fun _ _ _ => rfl, rfl, fun a c => help_request_delivered _ (replacement_core s) a c trivial⟩

/-- Gating a real request prevents delivery even when its routed device passes the test. -/
theorem held_request_fails (s : Setting) :
    let p := { replacement s with code := fun _ _ => Code.holdForReview }
    p.after.dispatch .deskPhone .urgentHelp = true ∧
      ¬ Delivered p .visitor .urgentHelp ∧ ¬ Core p := by
  refine ⟨rfl, Bool.noConfusion, fun h => ?_⟩
  have released := h.helpRelease .visitor
  cases released

end Safeguarding

end DDF.Reality.DisputeResolutionEngine
