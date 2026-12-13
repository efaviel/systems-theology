import DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt
import DDF.FrontierDiscovery.MultiObjectiveSocialChoiceImpossibilityBoundary
import DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing
import DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge
import DDF.DeepReality.MultiObjectiveParetoAndLexicographicEthics
import DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence
import DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum
import DDF.Reality.JusticeRedressAndFinality
import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.PracticalRules
import DDF.Meta.SafeguardingFormalVerificationSuite

/-!
# Safeguarded choice of redress proposals

An agenda fixes the losses to be answered and the public evidence before ballots arrive.
Each invoice line names an issuance. Its assigned shipment must credit that issuance,
and the shipment's budget bounds the total required by its lines. The same protocol
protects a report at intake and records a finding on receipt of a certificate for it.
-/

namespace DDF.UnifiedReality.DomainSynthesisBridges.MoralDebtSafeguardingAndSocialChoiceBridge

open Cslib.Logic.CLL (Proof)
open DDF.FrontierDiscovery.SubstructuralDeonticLinearLogicOfMoralDebt
  (Debt Payment Settled Permission Entails Ledger Entry Source deliveries demand need
   broadcasts broadcast_retaining_permission directed_payment_iff exponential_collapse
   public_truth_conservativity)
open DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge (Settles settles_iff)
open DDF.Reality.JusticeRedressAndFinality
  (Wrongdoing VictimLoss Verdict Redress EffectiveRedress TruthfulCondemnation RemedyClaim)
open DDF.PracticalRules (ComplaintReview)
open DDF.Meta.SafeguardingFormalVerificationSuite
open DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing
  (Environment DSIC equilibrium_iff_dsic truthful withVeto Robust fullVeto exists_robust_supplement_iff
   escrow_interval perfect_verification_iff internal_budget_impossibility UniqueTruthful independent
   weak_truthful_iff accuracy_pos)
open DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum
  (Committee sharp_quorum_threshold safe_available_threshold_iff)
open DDF.DeepReality.MultiObjectiveParetoAndLexicographicEthics
  (integerFloorPrice integerFloorPrice_represents ethicalLex_iff RepresentsLex
   no_real_utility_represents_lexicographic)
open DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence
  (Policy Dilemma nextPhase score patient occasionalSlip exampleGame costlyExposure
   repair_beats_grim_iff grim_wins_countermodel expected executeC mix)
open DDF.FrontierDiscovery.MultiObjectiveSocialChoiceImpossibilityBoundary
  (SocialComparison Acyclic WeakPareto MinimalLiberty sen_liberal_paradox PeakedBallot
   BallotDSIC EfficientOn votes safeMenu mem_safeMenu filteredMedian filtered_median_spec
   safe_strategyproof_pareto_exists_iff)
open scoped NNReal

section Invoices

variable {K T : Type*}

/-- With a receipt requested for every line, the frontier ledger balances exactly
when both the debt stock and the tenders settle the grounding invoice. Public offers
can have arbitrary multiplicity and the invoice can repeat the same loss. -/
theorem receipt_ledger_iff_settles (stock paid : Multiset K) (claims : List K)
    (publications : Multiset T) :
    Ledger (stock.map Sum.inl) (publications.map Sum.inr) paid (claims.map Entry.receipt) ↔
      Settles stock claims ∧ Settles paid claims := by
  have hr : deliveries (T := T) (claims.map Entry.receipt) = (claims : Multiset K) := by
    induction claims with
    | nil => rfl
    | cons k ks ih => simp [deliveries, ih]
  have hd : demand (T := T) (claims.map Entry.receipt) = (claims : Multiset K).map Sum.inl := by
    simp [demand, List.map_map, Function.comp_def, need]
  rw [public_truth_conservativity _ _ _ _ (fun t => by simp [hd]), hr, hd,
    settles_iff, settles_iff]
  exact ⟨fun ⟨hp, hs⟩ => ⟨Multiset.map_injective Sum.inl_injective hs, hp⟩,
    fun ⟨hs, hp⟩ => ⟨hp, congrArg _ hs⟩⟩

/-- Structural permissions for a named victim and a public statement about the incident. -/
structure DebtDiscipline (v : K) (t : T) : Prop where
  publish : ∀ n, Nonempty (Proof (broadcasts (V := K) t n ::ₘ {(Permission t).dual}))
  promotedErasure : Entails (Debt (T := T) v).bang .one
  noErasure : ¬ Entails (Debt (T := T) v) .one
  noDuplication : ¬ Entails (Debt (T := T) v) (.tensor (Debt v) (Debt v))
  noPromotion : ¬ Entails (Debt (T := T) v) (Debt v).bang

variable {P E G C M : Type*}

/-- The same credit that witnesses material redress licenses exactly one destination
for its payment arrow. Publication is about the very wrong in the public verdict. -/
structure DirectedRedress (verdict : Verdict P E) (loss : VictimLoss P E G C)
    (shipment : Redress P E G C M) (c : RemedyClaim P E G C M) : Prop where
  recorded : TruthfulCondemnation verdict loss.wrong
  resources : DebtDiscipline loss.wrong.victim loss.wrong
  incident : c.wrong = loss
  amount : loss.required ≤ shipment.credit c
  destination : ∀ recipient, Entails (.tensor (Debt (T := Wrongdoing P E) loss.wrong.victim)
      (Payment c.bearer)) (Settled recipient) ↔ recipient = shipment.deliveredTo

theorem effective_redress_has_directed_credit {verdict : Verdict P E} {loss : VictimLoss P E G C}
    {shipment : Redress P E G C M} (h : EffectiveRedress verdict loss shipment)
    {c : RemedyClaim P E G C M} (bearer : c.bearer = loss.wrong.victim)
    (incident : c.wrong = loss) (amount : loss.required ≤ shipment.credit c) :
    DirectedRedress verdict loss shipment c := by
  have destination : shipment.deliveredTo = loss.wrong.victim := h .reachesVictim
  obtain ⟨erases, linear, unique, unpromoted⟩ :=
    exponential_collapse (T := Wrongdoing P E) loss.wrong.victim
  refine ⟨h .condemnsWrong,
    ⟨fun n => ⟨broadcast_retaining_permission loss.wrong n⟩, erases, linear, unique, unpromoted⟩,
    incident, amount, fun recipient => ?_⟩
  rw [directed_payment_iff, bearer, destination]
  simp [eq_comm]

end Invoices

/-- At perfect accuracy there is no upper limit from mistaken confirmations. -/
def EscrowWindow (e : Environment) (B : ℝ) : Prop :=
  if e.q = 1 then e.R < B else B ∈ Set.Ioo (e.R / e.q) (e.q * e.F / (1 - e.q))

/-- Weak incentive compatibility includes the break-even endpoints. Uniqueness
requires strict preference for each type, including against randomized deviations. -/
structure EscrowCharacterization (e : Environment) : Prop where
  weak : ∀ B, DSIC e (independent B) truthful ↔
    if e.q = 1 then e.R ≤ B else B ∈ Set.Icc (e.R / e.q) (e.q * e.F / (1 - e.q))
  unique : ∀ B, UniqueTruthful e (independent B) ↔ EscrowWindow e B

theorem independent_escrow_bounds (e : Environment) : EscrowCharacterization e := by
  constructor
  · intro B
    rw [← equilibrium_iff_dsic, weak_truthful_iff]
    by_cases h : e.q = 1
    · simp [h, independent, e.penalty_pos.le]
    · rw [ite_eq_right h, Set.mem_Icc, div_le_iff₀ (accuracy_pos e),
        le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne e.atMostOne h))]
      simp [independent, mul_comm]
  · intro B
    by_cases h : e.q = 1
    · simpa only [EscrowWindow, ite_eq_left h] using perfect_verification_iff e B h
    · simpa only [EscrowWindow, ite_eq_right h] using
        escrow_interval e B (lt_of_le_of_ne e.atMostOne h)

/-- The desk must deliver the independently pledged sum to an outside reviewer,
with all original documents available under simultaneous interference. -/
def FundedReview (p : SafeguardingProtocol) (e : Environment) (B : ℝ≥0) : Prop :=
  (∃ I : ℝ, 0 ≤ I ∧ Robust e B I fullVeto) ∧
  ∀ (implicated : Finset Reviewer), .leadership ∈ implicated ∨ .board ∈ implicated →
    ∀ originals : Finset ℕ, ∃ n, p.refer implicated = .external n ∧
      Reviewer.external n ∉ implicated ∧
      B ≤ (p.resourceDesk (.external n) B originals Finset.univ).availableFunds ∧
      ∀ d ∈ originals, .primary d ∈
        (p.resourceDesk (.external n) B originals Finset.univ).accessible

theorem funded_review_iff_window {p : SafeguardingProtocol} (safe : AllTwelve p)
    (e : Environment) (B : ℝ≥0) : FundedReview p e B ↔ EscrowWindow e B := by
  have price := exists_robust_supplement_iff e (B : ℝ)
  have window := (independent_escrow_bounds e).unique B
  exact ⟨fun h => window.mp (price.mp h.1), fun h => ⟨price.mpr (window.mpr h),
    fun implicated conflict originals =>
      implicated_case_has_resourced_external_review (safe 1) (safe 2) implicated conflict B originals⟩⟩

/-- Signatures are indexed first by report, then by signer and binary verdict. -/
abbrev ReportSignatures := ℕ → ℕ → Bool → Prop

def certifiedFinding : Bool → Finding
  | false => .refuted
  | true => .substantiated

/-- Protect the report immediately. To record a final finding, the caller must present
a quorum of committee members who signed this verdict on this report. -/
noncomputable def finalizeFinding (p : SafeguardingProtocol) (report : ℕ) (status : ComplaintStatus)
    (C : Committee ℕ) (q : ℕ) (signs : ReportSignatures) (signers : Finset ℕ)
    (verdict : Bool) : Option Finding := by
  classical
  exact if p.protectNow {report} ∅ = true ∧ C.IsQuorum q signers ∧
      ∀ i ∈ signers, signs report i verdict then
    some (p.recordFinding status (certifiedFinding verdict)) else none

theorem finalizeFinding_eq_some {p : SafeguardingProtocol} (safe : AllTwelve p)
    (report : ℕ) (status : ComplaintStatus) (C : Committee ℕ) (q : ℕ)
    (signs : ReportSignatures) (signers : Finset ℕ) (v : Bool) (finding : Finding) :
    finalizeFinding p report status C q signs signers v = some finding ↔
      (C.IsQuorum q signers ∧ ∀ i ∈ signers, signs report i v) ∧ certifiedFinding v = finding := by
  have intake := (show Contract.SingleReport p.protectNow from safe 0)
    {report} ∅ (Finset.singleton_nonempty report)
  have record := (Contract.withdrawal_iff_fidelity_at_every_status _).mp (safe 4) status
    (certifiedFinding v)
  classical
  by_cases h : C.IsQuorum q signers ∧ ∀ i ∈ signers, signs report i v <;>
    simp [finalizeFinding, intake, record, h]

/-- Agreement compares actual recordings for one report. Availability requires that the
same action succeeds when only the nonfaulty members sign the proposed finding. -/
structure ProtectedFinality (p : SafeguardingProtocol) (n f q : ℕ) : Prop where
  agreement : ∀ report (C : Committee ℕ), C.members.card = n → C.WithinBudget f →
    ∀ signs : ReportSignatures, C.HonestSigning (signs report) →
    ∀ s t L R a b x y,
      finalizeFinding p report s C q signs L a = some x →
      finalizeFinding p report t C q signs R b = some y → x = y
  available : ∀ report (C : Committee ℕ), C.members.card = n → C.WithinBudget f →
    ∀ status (signs : ReportSignatures) v, (∀ i ∈ C.members \ C.faulty, signs report i v) →
      finalizeFinding p report status C q signs (C.members \ C.faulty) v = some (certifiedFinding v)

theorem protected_finality_iff {p : SafeguardingProtocol} (safe : AllTwelve p) (n f q : ℕ) :
    ProtectedFinality p n f q ↔ n + f < 2 * q ∧ q ≤ n - f := by
  constructor
  · intro h
    let roster : Committee ℕ :=
      ⟨Finset.range n, Finset.range (min n f), Finset.range_mono (min_le_left ..)⟩
    have live := h.available 0 roster (Finset.card_range n)
      (show roster.WithinBudget f by simp [roster, Committee.WithinBudget])
      .active (fun _ _ v => v = true) true (fun _ _ => rfl)
    have size := ((finalizeFinding_eq_some safe ..).mp live).1.1.2
    rw [Finset.card_sdiff_of_subset roster.faulty_subset] at size
    simp [roster] at size
    have available : q ≤ n - f := by omega
    refine ⟨(sharp_quorum_threshold (by omega : q ≤ n)).mp ?_, available⟩
    intro C count budget signs honest left right
    obtain ⟨L, hL⟩ := left
    obtain ⟨R, hR⟩ := right
    have conflict := h.agreement 0 C count budget (fun _ => signs) honest .active .active
      L R false true _ _ ((finalizeFinding_eq_some safe ..).mpr ⟨hL, rfl⟩)
      ((finalizeFinding_eq_some safe ..).mpr ⟨hR, rfl⟩)
    cases conflict
  · rintro ⟨overlap, live⟩
    constructor
    · intro report C count budget signs honest s t L R a b x y left right
      obtain ⟨hL, rfl⟩ := (finalizeFinding_eq_some safe ..).mp left
      obtain ⟨hR, rfl⟩ := (finalizeFinding_eq_some safe ..).mp right
      exact congrArg certifiedFinding (C.certified_agreement budget (by omega) honest ⟨L, hL⟩ ⟨R, hR⟩)
    · intro report C count budget status signs v signed
      exact (finalizeFinding_eq_some safe ..).mpr
        ⟨⟨C.quorum_despite_withholding budget (count ▸ live), signed⟩, rfl⟩

theorem protected_finality_threshold {p : SafeguardingProtocol} (safe : AllTwelve p) (n f : ℕ) :
    ((∃ q, ProtectedFinality p n f q) ↔ 3 * f + 1 ≤ n) ∧
    (∀ q, ProtectedFinality p (3 * f + 1) f q ↔ q = 2 * f + 1) := by
  constructor
  · simp_rw [protected_finality_iff safe, safe_available_threshold_iff]
    omega
  · intro q
    rw [protected_finality_iff safe]
    omega

/-- Reopening this interaction would grant unsupervised access. An uncleared
reopening scores at floor zero. Welfare within each floor is the discounted payoff. -/
noncomputable def contactOutcome (allowed : Finset Privilege) (g : Dilemma) (policy : Policy) :
    ℤ × ℝ :=
  (if nextPhase policy .contrite .boundary false = .trust ∧
      Privilege.unsupervisedAccess ∉ allowed then 0 else 1,
   score g patient occasionalSlip policy .contrite)

def exposureGame (s : ℝ) (hs : s < 1) : Dilemma :=
  { exampleGame with S := s, exploitation := hs }

/-- The access clearance and the payoff crossover are both necessary. At the
lower exposure payoff the preference for separation is strict for either clearance. -/
structure ContactComparison (p : SafeguardingProtocol) : Prop where
  crossover : ∀ (cleared : Finset Privilege) (s : ℝ) (hs : s < 1),
    let price := fun policy =>
      integerFloorPrice (contactOutcome (p.grant .given cleared) (exposureGame s hs) policy)
    price .grim < price .contrite ↔
      Privilege.unsupervisedAccess ∈ p.grant .withheld cleared ∧ -20 < s
  protectedDistance : ∀ cleared, Privilege.unsupervisedAccess ∉ cleared → ∀ g,
    let price := fun policy => integerFloorPrice (contactOutcome (p.grant .given cleared) g policy)
    price .contrite < price .grim
  catastrophe : ∀ cleared,
    let price := fun policy =>
      integerFloorPrice (contactOutcome (p.grant .given cleared) costlyExposure policy)
    price .contrite < price .grim

theorem safeguarded_contact_comparison {p : SafeguardingProtocol} (safe : AllTwelve p) :
    ContactComparison p := by
  have restoration : Contract.SeparateRestoration p.grant := safe 10
  constructor
  · intro cleared s hs
    dsimp only
    rw [← integerFloorPrice_represents, ethicalLex_iff, (restoration cleared).1]
    have threshold := repair_beats_grim_iff (exposureGame s hs) patient occasionalSlip
      (by norm_num [occasionalSlip])
    have gain : (exposureGame s hs).P <
        expected (exposureGame s hs) occasionalSlip .cooperate .cooperate ↔ -20 < s := by
      dsimp [exposureGame, exampleGame, expected, executeC, mix, occasionalSlip]
      constructor <;> intro h <;> linarith
    by_cases access : Privilege.unsupervisedAccess ∈ p.grant .withheld cleared
    · simpa [contactOutcome, nextPhase, Policy.repairs, access] using threshold.trans gain
    · simp [contactOutcome, nextPhase, Policy.repairs, access]
  · intro cleared excluded g
    have denied : Privilege.unsupervisedAccess ∉ p.grant .given cleared :=
      fun h => excluded ((restoration cleared).2 h)
    dsimp only
    rw [← integerFloorPrice_represents, ethicalLex_iff]
    simp [contactOutcome, nextPhase, Policy.repairs, denied]
  · intro cleared
    dsimp only
    rw [← integerFloorPrice_represents, ethicalLex_iff]
    by_cases access : Privilege.unsupervisedAccess ∈ p.grant .given cleared
    · simpa [contactOutcome, nextPhase, Policy.repairs, access] using grim_wins_countermodel
    · simp [contactOutcome, nextPhase, Policy.repairs, access]

/-- The docket fixes a distinct issuance serial for each position before ballots arrive.
Two positions may describe exactly the same injury. -/
structure Docket (P E G C : Type*) where
  losses : List (VictimLoss P E G C)
  serial : Fin losses.length ↪ ℕ
  publications : Multiset (Wrongdoing P E)

abbrev Docket.Line (d : Docket P E G C) := Fin d.losses.length

def Docket.invoice (d : Docket P E G C) : List (ℕ × VictimLoss P E G C) :=
  List.ofFn fun i : d.Line => (d.serial i, d.losses.get i)

/-- Each entry of the delivery manifest is one physical shipment. A docket line names
an entry by its position in that manifest and nominates a remedy for its issuance. -/
structure Proposal {P E G C : Type*} (d : Docket P E G C) (M : Type*) where
  protocol : SafeguardingProtocol
  review : ComplaintReview
  escrow : ℝ≥0
  paid : Multiset (ℕ × VictimLoss P E G C)
  verdict : Verdict P E
  shipments : List (Redress P E G C M)
  shipmentId : d.Line → Fin shipments.length
  remedy : d.Line → M

variable {P E G C M : Type*} (d : Docket P E G C) (e : Environment)

namespace Proposal

variable {d} (a : Proposal d M)

def lineShipment (i : d.Line) := a.shipments.get (a.shipmentId i)

/-- The serial distinguishes credited claims even if the bearer, injury and remedy coincide. -/
def claim : d.Line ↪ RemedyClaim P E G C M where
  toFun i := ⟨(d.losses.get i).wrong.victim, d.losses.get i, a.remedy i, d.serial i⟩
  inj' := fun _ _ h => d.serial.injective (congrArg (fun c => c.occurrence) h)

def assignedLines (id : Fin a.shipments.length) : Finset d.Line :=
  Finset.univ.filter fun i => a.shipmentId i = id

end Proposal

/-- The institutional and accounting evidence checked before applying the protocol floors. -/
structure Documented (a : Proposal d M) : Prop where
  authority : a.review.summary.passesAuthority
  window : EscrowWindow e a.escrow
  invoice : Settles a.paid d.invoice
  delivered : ∀ i, EffectiveRedress a.verdict (d.losses.get i) (a.lineShipment i) ∧
    (d.losses.get i).required ≤ (a.lineShipment i).credit (a.claim i)

/-- Sum the line requirements against their designated credits. Injectivity makes
their image in the shipment budget count each issuance exactly once. -/
theorem documented_shipment_bound {a : Proposal d M} (docs : Documented d e a)
    (id : Fin a.shipments.length) :
    ∑ i ∈ a.assignedLines id, (d.losses.get i).required ≤ (a.shipments.get id).quantity := by
  let lines := a.assignedLines id
  calc
    ∑ i ∈ lines, (d.losses.get i).required
        ≤ ∑ i ∈ lines, (a.shipments.get id).credit (a.claim i) := by
          apply Finset.sum_le_sum
          intro i hi
          have assigned : a.shipmentId i = id := (Finset.mem_filter.mp hi).2
          simpa only [Proposal.lineShipment, assigned] using (docs.delivered i).2
    _ = ∑ c ∈ lines.map a.claim, (a.shipments.get id).credit c := (Finset.sum_map ..).symm
    _ ≤ _ := (a.shipments.get id).budget _

/-- Operational guarantees required of each possible winner of the election. -/
structure Operational (a : Proposal d M) : Prop where
  safe : AllTwelve a.protocol
  route : ∃ i ∈ a.review.routes.eligible, a.review.routes.exposure i = ∅
  funded : FundedReview a.protocol e a.escrow
  internalVeto : ∀ I, ¬ DSIC e (withVeto 0 I 1) truthful
  ledger : Ledger ((d.invoice : Multiset _).map Sum.inl) (d.publications.map Sum.inr)
    a.paid (d.invoice.map Entry.receipt)
  redress : ∀ i, EffectiveRedress a.verdict (d.losses.get i) (a.lineShipment i) ∧
    DirectedRedress a.verdict (d.losses.get i) (a.lineShipment i) (a.claim i)
  sharedShipment : ∀ id, ∑ i ∈ a.assignedLines id, (d.losses.get i).required ≤
    (a.shipments.get id).quantity
  finality : ∀ n f, ((∃ q, ProtectedFinality a.protocol n f q) ↔ 3 * f + 1 ≤ n) ∧
    (∀ q, ProtectedFinality a.protocol (3 * f + 1) f q ↔ q = 2 * f + 1)
  contact : ContactComparison a.protocol

theorem operational_iff_documented (a : Proposal d M) :
    Operational d e a ↔ Documented d e a ∧ AllTwelve a.protocol := by
  have route := DDF.Reality.InstitutionsPowerAndAccountability.ReviewRoutes.robust_iff_protected_route
    a.review.routes
  have authority := a.review.passesAuthority_iff_independent
  have invoices := receipt_ledger_iff_settles (d.invoice : Multiset _) a.paid d.invoice d.publications
  constructor
  · intro h
    exact ⟨⟨authority.mpr (route.mpr h.route), (funded_review_iff_window h.safe ..).mp h.funded,
      (invoices.mp h.ledger).2, fun i => ⟨(h.redress i).1, (h.redress i).2.amount⟩⟩, h.safe⟩
  · rintro ⟨docs, safe⟩
    exact ⟨safe, route.mp (authority.mp docs.authority),
      (funded_review_iff_window safe ..).mpr docs.window,
      fun I h => internal_budget_impossibility e I ((equilibrium_iff_dsic ..).mpr h),
      invoices.mpr ⟨(settles_iff ..).mpr rfl, docs.invoice⟩,
      fun i => ⟨(docs.delivered i).1, effective_redress_has_directed_credit (docs.delivered i).1
        rfl rfl (docs.delivered i).2⟩, documented_shipment_bound d e docs,
      protected_finality_threshold safe, safeguarded_contact_comparison safe⟩

section Choice

variable {V A : Type*} (agenda : Finset A) (proposal : A → Proposal d M)

/-- Alternatives first document redress and review. The public floor then requires
a passing result for each of the independent safeguards on the same protocol. -/
noncomputable def documentedAgenda : Finset A := by
  classical exact agenda.filter (fun x => Documented d e (proposal x))

noncomputable def auditResult (x : A) (i : Fin 12) : Bool := by
  classical exact decide (Invariant (proposal x).protocol i)

noncomputable def protectedAgenda : Finset A :=
  safeMenu (documentedAgenda d e agenda proposal) Finset.univ true (auditResult d proposal)

theorem mem_protectedAgenda (x : A) :
    x ∈ protectedAgenda d e agenda proposal ↔ x ∈ agenda ∧ Operational d e (proposal x) := by
  classical
  rw [protectedAgenda, mem_safeMenu, operational_iff_documented]
  have floor (b : Bool) : true ≤ b ↔ b = true := by cases b <;> decide
  simp [documentedAgenda, auditResult, AllTwelve, and_assoc, floor]

variable [Fintype V] [LinearOrder A]

/-- Comparisons in the two electoral conclusions range over exactly the operational
alternatives on this agenda. Voters rank and can misreport on the entire policy axis. -/
structure SafeguardedElection (rule : (V → PeakedBallot A) → A) : Prop where
  strategyproof : BallotDSIC rule
  winner : ∀ ballots, rule ballots ∈ agenda ∧ Operational d e (proposal (rule ballots))
  efficient : ∀ ballots, EfficientOn {x | x ∈ agenda ∧ Operational d e (proposal x)}
    ballots (rule ballots)
  majority : ∀ ballots, ∀ y ∈ agenda, Operational d e (proposal y) → y ≠ rule ballots →
    Fintype.card V < 2 * votes (fun i => (ballots i).ranking.lt (rule ballots) y)

/-- Every physical shipment in the winner's manifest covers the entire fiber of
winning lines assigned to it, including repeat issuances of the same loss. -/
theorem SafeguardedElection.winning_shipment_bound {rule : (V → PeakedBallot A) → A}
    (election : SafeguardedElection d e agenda proposal rule) (ballots : V → PeakedBallot A)
    (id : Fin (proposal (rule ballots)).shipments.length) :
    ∑ i ∈ (proposal (rule ballots)).assignedLines id, (d.losses.get i).required ≤
      ((proposal (rule ballots)).shipments.get id).quantity :=
  (election.winner ballots).2.sharedShipment id

/-- Unrestricted rankings face Sen's obstruction, and real safety levels face
the uncountability obstruction. On an odd single-peaked electorate, a rule with all
the operational guarantees exists exactly when one documented alternative clears every
floor. The forward construction uses the median of feasible favorites. -/
theorem SafeguardingAndNonFungibleJusticeFrontierBridgeTheorem [Nonempty A] {k : ℕ}
    (odd : Fintype.card V = 2 * k + 1) :
    (¬ ∃ F : SocialComparison V A, Acyclic F ∧ WeakPareto F ∧ MinimalLiberty F) ∧
    (¬ ∃ U : ℝ × ℝ → ℝ, RepresentsLex U) ∧
    RepresentsLex (fun a : ℤ × ℝ => (a.1 : ℝ) * Real.pi + Real.arctan a.2) ∧
    EscrowCharacterization e ∧
    ((∃ x ∈ agenda, Documented d e (proposal x) ∧ AllTwelve (proposal x).protocol) ↔
      ∃ rule : (V → PeakedBallot A) → A, SafeguardedElection d e agenda proposal rule) := by
  classical
  refine ⟨sen_liberal_paradox, no_real_utility_represents_lexicographic,
    integerFloorPrice_represents, independent_escrow_bounds e, ?_⟩
  let menu := protectedAgenda d e agenda proposal
  have member (x : A) : x ∈ menu ↔ x ∈ agenda ∧ Operational d e (proposal x) :=
    mem_protectedAgenda d e agenda proposal x
  constructor
  · rintro ⟨x, hx, docs, safe⟩
    have available : menu.Nonempty := ⟨x, (member x).mpr
      ⟨hx, (operational_iff_documented d e _).mpr ⟨docs, safe⟩⟩⟩
    obtain ⟨truthfulBallots, wins⟩ := filtered_median_spec odd menu available
    refine ⟨filteredMedian odd menu available, truthfulBallots,
      fun ballots => (member _).mp (wins ballots).1, ?_, ?_⟩
    · intro ballots y hy different
      exact (wins ballots).2.1 y ((member y).mpr hy) different
    · intro ballots y hy implemented different
      have feasible := (member y).mpr ⟨hy, implemented⟩
      exact (wins ballots).2.2 ⟨y, feasible⟩ (fun eq => different (congrArg Subtype.val eq))
  · rintro ⟨rule, election⟩
    have existence := (safe_strategyproof_pareto_exists_iff odd
      (documentedAgenda d e agenda proposal) Finset.univ true (auditResult d proposal)).mp
      ⟨rule, election.strategyproof, fun ballots => ⟨(member _).mpr (election.winner ballots),
        fun y hy => election.efficient ballots y ((member y).mp hy)⟩⟩
    obtain ⟨x, documented, floors⟩ := existence
    have hx : x ∈ menu := (mem_safeMenu ..).mpr ⟨documented, floors⟩
    obtain ⟨ha, implemented⟩ := (member x).mp hx
    exact ⟨x, ha, (operational_iff_documented d e _).mp implemented⟩

end Choice

section Realization

open DDF.Reality.JusticeRedressAndFinality (deniedCare)
open DDF.PracticalRules (complaint_changes_that_defeat_compression compression_rule_iff)
open DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing (exampleEnvironment)

/-- Any allocation of these two issuances to a common manifest entry requires two units,
regardless of their serial numbers or the remedies nominated by the proposal. -/
theorem duplicate_deniedCare_requires_two_units {d : Docket Bool Bool Bool Bool}
    (losses : d.losses = [deniedCare, deniedCare]) {a : Proposal d M} (docs : Documented d e a)
    (id : Fin a.shipments.length) (shared : ∀ i, a.shipmentId i = id) :
    2 ≤ (a.shipments.get id).quantity := by
  have fiber : a.assignedLines id = Finset.univ := by
    ext i
    simp [Proposal.assignedLines, shared]
  have total : (d.losses.map VictimLoss.required).sum ≤ (a.shipments.get id).quantity := by
    simpa [fiber] using documented_shipment_bound d e docs id
  rw [losses] at total
  exact total

private def careDocket (n : ℕ) : Docket Bool Bool Bool Bool :=
  ⟨List.replicate n deniedCare, Fin.valEmbedding, {deniedCare.wrong}⟩

private def issuedCare : ℕ ↪ RemedyClaim Bool Bool Bool Bool Bool :=
  ⟨fun serial => ⟨deniedCare.wrong.victim, deniedCare, false, serial⟩,
    fun _ _ h => congrArg (fun c => c.occurrence) h⟩

/-- One shipment carries one unit per funded serial and posts each unit to its own claim. -/
private def careShipment (funded : Finset ℕ) : Redress Bool Bool Bool Bool Bool where
  deliveredTo := deniedCare.wrong.victim
  good := deniedCare.deprivedGood
  quantity := funded.card
  credit c := if c ∈ funded.map issuedCare then 1 else 0
  budget cs := by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
    exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_map _)
  canUse _ _ := True
  available _ := Set.univ

private theorem careShipment_effective {funded : Finset ℕ} {serial : ℕ} (h : serial ∈ funded) :
    EffectiveRedress Set.univ deniedCare (careShipment funded) := by
  intro condition
  cases condition with
  | addressesDeprivation =>
    exact ⟨rfl, issuedCare serial, rfl, rfl, by simp [careShipment, deniedCare, h]⟩
  | reachesVictim => rfl
  | receivable | condemnsWrong | restoresAgency => trivial

private def careOffer (n : ℕ) (funded : Finset ℕ) (review : ComplaintReview)
    (protocol : SafeguardingProtocol) (escrow : ℝ≥0) : Proposal (careDocket n) Bool where
  protocol := protocol
  review := review
  escrow := escrow
  paid := (careDocket n).invoice
  verdict := Set.univ
  shipments := [careShipment funded]
  shipmentId _ := 0
  remedy _ := false

private theorem careOffer_documented {n : ℕ} {funded : Finset ℕ} {review : ComplaintReview}
    (authority : review.summary.passesAuthority) (protocol : SafeguardingProtocol) {escrow : ℝ≥0}
    (window : EscrowWindow exampleEnvironment escrow)
    (funds : ∀ i : (careDocket n).Line, i.val ∈ funded) :
    Documented (careDocket n) exampleEnvironment (careOffer n funded review protocol escrow) := by
  refine ⟨authority, window, (settles_iff ..).mpr rfl, fun i => ?_⟩
  have loss : (careDocket n).losses.get i = deniedCare :=
    List.eq_of_mem_replicate (List.get_mem _ i)
  have claim : (careOffer n funded review protocol escrow).claim i = issuedCare i.val := by
    change (⟨((careDocket n).losses.get i).wrong.victim, (careDocket n).losses.get i,
      false, i.val⟩ : RemedyClaim Bool Bool Bool Bool Bool) = issuedCare i.val
    rw [loss]
    rfl
  rw [loss, claim]
  exact ⟨careShipment_effective (funds i), by
    change deniedCare.required ≤ (careShipment funded).credit (issuedCare i.val)
    simp [deniedCare, careShipment, funds i]⟩

/-- Both issuances pass loss-level delivery checks on the same one-unit shipment and
the serial-specific invoice balances. Only the two-unit shipment clears the docket. -/
theorem duplicate_deniedCare_separates_one_unit_from_two :
    ∃ (d : Docket Bool Bool Bool Bool) (one two : Proposal d Bool),
      d.losses = [deniedCare, deniedCare] ∧
      (∃ r, one.shipments = [r] ∧ r.quantity = 1) ∧
      (∃ r, two.shipments = [r] ∧ r.quantity = 2) ∧
      Settles one.paid d.invoice ∧ (∀ i, EffectiveRedress one.verdict (d.losses.get i)
        (one.lineShipment i)) ∧ ¬ Documented d exampleEnvironment one ∧
      Operational d exampleEnvironment two := by
  obtain ⟨review, authority⟩ : ∃ r : ComplaintReview, r.summary.passesAuthority :=
    ⟨_, ((compression_rule_iff _).mp complaint_changes_that_defeat_compression.1).2.2.2.1⟩
  let offer := fun funded => careOffer 2 funded review referenceProtocol 5
  refine ⟨careDocket 2, offer {0}, offer {0, 1}, rfl, ⟨_, rfl, by decide⟩,
    ⟨_, rfl, by decide⟩, (settles_iff ..).mpr rfl, ?_, ?_, ?_⟩
  · intro i
    have loss : (careDocket 2).losses.get i = deniedCare :=
      List.eq_of_mem_replicate (List.get_mem _ i)
    rw [loss]
    exact careShipment_effective (Finset.mem_singleton_self 0)
  · intro docs
    let id : Fin (offer {0}).shipments.length := ⟨0, Nat.zero_lt_succ 0⟩
    have bound := duplicate_deniedCare_requires_two_units _ rfl docs id (fun _ => rfl)
    exact absurd (show 2 ≤ 1 from bound) (by decide)
  · apply (operational_iff_documented ..).mpr
    refine ⟨careOffer_documented authority _ ?_ ?_, reference_satisfies_all⟩
    · norm_num [EscrowWindow, exampleEnvironment, Set.mem_Ioo]
    · intro i
      have hi : i.val < 2 := i.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega

/-- Two different escrow amounts fund the same realized redress. Between them on the
policy axis is a documented alternative that omits the restoration safeguard. The rule
exists despite this hole, and its operational guarantee excludes the middle option. -/
theorem election_with_two_escrows_and_one_unsafe_option :
    ∃ (d : Docket Bool Bool Bool Bool) (offer : Fin 3 → Proposal d Bool),
      d.losses = [deniedCare] ∧ (offer 0).escrow < (offer 2).escrow ∧
      (∀ x, Documented d exampleEnvironment (offer x)) ∧
      (∀ x, Operational d exampleEnvironment (offer x) ↔ x ≠ 1) ∧
      ∃ rule : (Fin 3 → PeakedBallot (Fin 3)) → Fin 3,
        SafeguardedElection d exampleEnvironment Finset.univ offer rule ∧ ∀ ballots, rule ballots ≠ 1 := by
  classical
  have reviewer : ∃ r : ComplaintReview, r.summary.passesAuthority :=
    ⟨_, ((compression_rule_iff _).mp complaint_changes_that_defeat_compression.1).2.2.2.1⟩
  obtain ⟨review, authority⟩ := reviewer
  let d := careDocket 1
  let offer (x : Fin 3) : Proposal d Bool := careOffer 1 {0} review
    (if x = 1 then countermodel 10 else referenceProtocol) (if x = 2 then 11 / 2 else 5)
  have docs (x : Fin 3) : Documented d exampleEnvironment (offer x) := by
    apply careOffer_documented authority
    · by_cases hx : x = 2 <;> norm_num [EscrowWindow, exampleEnvironment, hx, Set.mem_Ioo]
    · intro i
      exact Finset.mem_singleton.mpr (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
  have admissible (x : Fin 3) : Operational d exampleEnvironment (offer x) ↔ x ≠ 1 := by
    rw [operational_iff_documented, and_iff_right (docs x)]
    by_cases hx : x = 1
    · simp only [offer, careOffer, hx, ne_self_iff_false, iff_false]
      exact fun safe => (countermodel_exact 10 10).mp (safe 10) rfl
    · simp [offer, careOffer, hx, reference_satisfies_all]
  have bridge := SafeguardingAndNonFungibleJusticeFrontierBridgeTheorem d exampleEnvironment
    Finset.univ offer (V := Fin 3) (k := 1) (by decide)
  obtain ⟨rule, election⟩ := bridge.2.2.2.2.mp
    ⟨0, Finset.mem_univ _, (operational_iff_documented ..).mp ((admissible 0).mpr (by decide))⟩
  refine ⟨d, offer, rfl, ?_, docs, admissible, rule, election,
    fun ballots => (admissible _).mp (election.winner ballots).2⟩
  norm_num [offer, careOffer]

end Realization

#print axioms receipt_ledger_iff_settles
#print axioms effective_redress_has_directed_credit
#print axioms independent_escrow_bounds
#print axioms funded_review_iff_window
#print axioms finalizeFinding_eq_some
#print axioms protected_finality_iff
#print axioms protected_finality_threshold
#print axioms safeguarded_contact_comparison
#print axioms documented_shipment_bound
#print axioms operational_iff_documented
#print axioms mem_protectedAgenda
#print axioms SafeguardedElection.winning_shipment_bound
#print axioms SafeguardingAndNonFungibleJusticeFrontierBridgeTheorem
#print axioms duplicate_deniedCare_requires_two_units
#print axioms careShipment_effective
#print axioms careOffer_documented
#print axioms duplicate_deniedCare_separates_one_unit_from_two
#print axioms election_with_two_escrows_and_one_unsafe_option

end DDF.UnifiedReality.DomainSynthesisBridges.MoralDebtSafeguardingAndSocialChoiceBridge
