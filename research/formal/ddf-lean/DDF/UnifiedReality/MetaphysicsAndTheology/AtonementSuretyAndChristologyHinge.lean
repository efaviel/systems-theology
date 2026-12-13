/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.MetaphysicsAndTheology.TheologyIncidenceAtonementCosmic
import DDF.Rivals.KantianDeontologyAndMoralPostulates
import DDF.Rivals.AugustinianReformedECT
import DDF.Hinges.CreatorVsCommissionedAgentHinge
import Lean.Util.CollectAxioms

/-!
# Voluntary Atonement Surety, Debt Saturation, and the Christology Hinge

## For Mathematical & Formal-Methods Researchers
This module couples four-axis atonement records (`ConsentedAtonementCase`,
`ValidVoluntaryAtonement`), duress-invalidation contract law
(`valid_excludes_duress`, `coerced_surety_forbids_valid_atonement`), saturated-horizon
moral-debt accounting (`debt_saturation_forces_outside_surety_iff`), holder-signed
vertical remission (`VerticalCharge`, `holder_only_remission`,
`full_collection_iff_tender`), and Hinge 3 Christology coupling
(`funded_bearer_closes_gates`, `hinge3_satisfaction_conditional_coupling`,
`atonement_surety_and_christology_hinge_master`). Key mathematical invariants:
any duress on either the surety or the victim unconditionally voids valid
atonement, while a non-coercive four-axis witness is constructively realizable
(`voluntary_four_axis_atonement_realizable`); whenever future dutiful baseline
output equals future duty (`∀ t, u t = d t`), self-generated surplus is identically
zero so clearing any strictly positive past principal `debt > 0` requires an
outside price (`debt ≤ outside`) or holder-authorized remission; and under a
lifetime punitive ceiling, collection rules separate cleanly from satisfaction
tender while leaving Hinge 3 (divine Creator vs. commissioned agent) conditional
on explicit institutional and provenance gates.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
formalizes the structural mechanics of voluntary surety and restorative atonement
without caricature. First, coerced substitution is proved incoherent: an
involuntary surety or a pressured victim voids valid reconciliation, refuting
every caricature of atonement as cosmic abuse. Second, the debt-saturation
theorem captures the classic Anselmian and covenantal accounting insight: future
obedience merely meets future duty and yields zero surplus to erase an already
incurred positive deficit, requiring either holder-signed remission or voluntary
outside surety. Third, the Christology hinge tracks honestly what follows from
the satisfaction-and-remission gates without collapsing distinct Christological
commitments prematurely.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Isaiah 42:3** (*"a bruised reed he will not break, and a faintly burning wick
  he will not quench"*): Resonates with `coerced_surety_forbids_valid_atonement`
  and `victim_consent_of_valid_atonement`, establishing that genuine redemptive
  reconciliation excludes duress against either the bearer or the wounded.
- **Isaiah 53:4-6 & 2 Corinthians 5:18-21** (*"upon him was the chastisement that
  brought us peace... God was reconciling the world to himself"*): Resonates with
  `debt_saturation_forces_outside_surety_iff` and `voluntary_four_axis_atonement_realizable`,
  where an unpayable accumulated deficit is met by voluntary outside surety and
  holder-authorized remission rather than coerced extraction.
- **Matthew 11:28-30** (*"Come to me, all who labor and are heavy laden, and I
  will give you rest"*): Resonates with `holder_only_remission` and non-coercive
  four-axis reconciliation, offering uncoerced rest and release rather than
  crushing perpetual exaction.
-/

namespace DDF.UnifiedReality.MetaphysicsAndTheology.AtonementSuretyAndChristologyHinge

open DDF.Theology.AtonementModelsComparativeTaxonomy
open DDF.LawAndEthics.ContractConsentCoercionAndDuress
open DDF.CorruptionAndFormation.RedemptionHealingAndConsummation (Participant)
open DDF.UnifiedReality.MetaphysicsAndTheology.TheologyIncidenceAtonementCosmic (ConsentSound)
open DDF.Rivals.KantianDeontologyAndMoralPostulates
open DDF.Kernel.BlindDiscoveryMathBridges (selfSurplus)
open DDF.Kernel.LogosOneRealityBridge (active_tensions_formal_diagnostics)
open DDF.Reality.JusticeRedressAndFinality
open DDF.Rivals.AugustinianReformedECT
open DDF.Theology.IncarnationTwoNaturesLogicalConsistency
open DDF.Reality.TypedBridgeConstitution

noncomputable section

variable {P E G A Fact Exit Resource : Type}

structure ConsentedAtonementCase (P E G A Fact Exit Resource : Type) extends Case P E G A where
  suretyDecision : Decision Fact Exit Resource
  victimDecision : Decision Fact Exit Resource

structure ValidVoluntaryAtonement (c : ConsentedAtonementCase P E G A Fact Exit Resource)
    (r : Record c.toCase) : Prop where
  complete : Complete r
  realizable : RealizableRecord c.toCase r
  surety : ValidConsent c.suretyDecision
  encounter : ConsentSound c.toCase (r .covenantFracture) c.victimDecision

theorem victim_consent_of_valid_atonement {c : ConsentedAtonementCase P E G A Fact Exit Resource}
    {r : Record c.toCase} (h : ValidVoluntaryAtonement c r) : ValidConsent c.victimDecision :=
  h.encounter.recorded (h.complete .covenantFracture).1.2.2.1

theorem valid_excludes_duress {d : Decision Fact Exit Resource} (h : ValidConsent d) :
    ¬ Duress d := fun pressure =>
  duress_voids_agreement (parties := ({()} : Set Unit)) (decisions := fun _ => d)
    ⟨(), rfl, pressure⟩ ⟨⟨(), rfl⟩, fun _ _ => h, d.proposal, fun _ _ => rfl⟩

theorem coerced_surety_forbids_valid_atonement (c : ConsentedAtonementCase P E G A Fact Exit Resource)
    (pressure : Duress c.suretyDecision) : ¬ ∃ r, ValidVoluntaryAtonement c r :=
  fun ⟨_, h⟩ => valid_excludes_duress h.surety pressure

/-- Each role affirms its own disclosed offer with an available, unpenalized refusal. -/
def freeDecision (offer : ℕ) : Decision Unit Unit Unit where
  proposal := ⟨offer, .ordinary, Set.univ, Set.univ, False⟩
  person := { majority := 18, minimumAge := fun _ => 18, age := 18, canDecide := fun _ => True }
  response := ⟨true, false, false, false⟩
  disclosed := Set.univ
  understood := True
  exits := Set.univ
  usable := Set.univ
  reprisals := ∅
  threatened := False
  controls := ∅
  conditioned := ∅

theorem freeDecision_valid (offer : ℕ) : ValidConsent (freeDecision offer) := by
  refine ⟨⟨le_rfl, trivial⟩, ?_, fun h => h.elim (by decide : Purpose.ordinary ≠ .exploitative) id,
    id, Set.disjoint_empty _⟩
  exact ⟨⟨Or.inl rfl, rfl, rfl⟩, trivial, Set.Subset.rfl, fun _ h => h.1,
    ⟨(), trivial, trivial⟩, Set.disjoint_empty _⟩

def voluntaryIncident : ConsentedAtonementCase Participant Unit Unit Unit Unit Unit Unit :=
  ⟨Incident.dossier, freeDecision 0, freeDecision 1⟩

theorem voluntary_four_axis_atonement_realizable :
    ∃ r : Record voluntaryIncident.toCase, ValidVoluntaryAtonement voluntaryIncident r ∧
      ValidConsent voluntaryIncident.suretyDecision ∧ ValidConsent voluntaryIncident.victimDecision ∧
      ¬ Duress voluntaryIncident.suretyDecision ∧ ¬ Duress voluntaryIncident.victimDecision := by
  have h := Incident.integrated_synthesis_minimal
  have surety := freeDecision_valid 0
  have victim := freeDecision_valid 1
  exact ⟨course Incident.remedies Incident.injured Incident.synthesis,
    ⟨h.2.1, h.2.2.2.2.2, surety, ⟨fun _ => victim⟩⟩,
    surety, victim, valid_excludes_duress surety, valid_excludes_duress victim⟩

/-- At a saturated horizon the two ledgers give the same outside price. The price
can be a holder's release. It must be supplied as payment if release is excluded. -/
theorem debt_saturation_forces_outside_surety_iff (due : ℕ → ℕ) (u d : ℕ → ℚ)
    {debt : ℕ} (positive : 0 < debt) :
    ((∀ t, u t = d t) → ∀ N outside : ℕ,
      (CanSettle (Finset.range N) due due debt outside ↔
        (debt : ℚ) - (selfSurplus u d N + outside) ≤ 0) ∧
      ((debt : ℚ) - (selfSurplus u d N + outside) ≤ 0 ↔ debt ≤ outside) ∧
      0 < (debt : ℚ) - selfSurplus u d N) ∧
    (∀ s : ℚ, 0 < s → (∀ t, d t + s ≤ u t) →
      ∃ N : ℕ, 0 < N ∧ (debt : ℚ) - selfSurplus u d N ≤ 0) := by
  obtain ⟨saturated, surplus⟩ := active_tensions_formal_diagnostics.{0, 0}.1
  constructor
  · intro eq N outside
    have price := saturated u d eq (debt : ℚ) outside N
    have same : (debt : ℚ) ≤ outside ↔ debt ≤ outside := by exact_mod_cast Iff.rfl
    have noPay := saturated u d eq (debt : ℚ) 0 N
    refine ⟨(dutiful_work_leaves_principal _ _ _ _).trans (price.trans same).symm,
      price.trans same, ?_⟩
    have hd : (0 : ℚ) < debt := by exact_mod_cast positive
    simpa using lt_of_not_ge (fun h => hd.not_ge (noPay.mp (by simpa using h)))
  · intro s hs gain
    obtain ⟨N, hN, covers⟩ := surplus u d (D := (debt : ℚ)) hs (by exact_mod_cast positive) gain
    exact ⟨N, hN, sub_nonpos.mpr covers⟩

/-- The holder owns the vertical claim. A dated pardon takes effect only under its
holder's signature. Gross credit measures the opening charge in the same units. -/
structure VerticalCharge (P : Type) where
  holder : P
  principal : ℕ∞
  conduct : ℕ → Choice
  tender : P → ℕ∞
  pardon : Option (P × ℕ)

def VerticalCharge.remissionEpoch [DecidableEq P] (v : VerticalCharge P) : ℕ∞ :=
  match v.pardon with
  | none => ⊤
  | some (signer, t) => if signer = v.holder then (t : ℕ∞) else ⊤

def VerticalCharge.account [DecidableEq P] (v : VerticalCharge P) (payer : P) : Account where
  original := v.principal
  choice := v.conduct
  satisfied := decide (v.principal ≤ v.tender payer)
  remissionAt := v.remissionEpoch

theorem holder_only_remission [DecidableEq P] (v : VerticalCharge P) (t : ℕ) :
    v.remissionEpoch = (t : ℕ∞) ↔ v.pardon = some (v.holder, t) := by
  cases sign : v.pardon with
  | none => simp [VerticalCharge.remissionEpoch, sign]
  | some request =>
    obtain ⟨p, date⟩ := request
    by_cases h : p = v.holder <;> simp [VerticalCharge.remissionEpoch, sign, h]

/-- A capped collection history cannot collect even the next tranche. The upstream
collection rule can then hold exactly when sufficient satisfaction was credited. -/
theorem full_collection_iff_tender [DecidableEq P] (v : VerticalCharge P) (p : P)
    (l : Life) (cap : ℕ) (limit : LifetimePunitiveCeiling l cap)
    (excess : ((cap + 1 : ℕ) : ℕ∞) ≤ (v.account p).assessed 0) :
    MandatoryFullCollection (v.account p) l ↔ v.principal ≤ v.tender p := by
  constructor
  · intro full
    by_contra short
    have uncovered : (v.account p).satisfied = false := by simp [VerticalCharge.account, short]
    obtain ⟨t, _, collected⟩ := full uncovered 0 (cap + 1) excess
    exact (Nat.not_succ_le_self cap) (collected.trans (limit t))
  · intro funded uncovered
    simp [VerticalCharge.account, funded] at uncovered

/-- The head acts through the human nature. Each represented person's participation
in the common act is a separate test on the court, even when the head consents. -/
def RepresentsHumanity {N : Type} (m : Frame P N) (c : Court P) : Prop :=
  m.HasVia c.head m.human HumanNature ∧
    ∀ q, c.representedDescendant q → c.personallyParticipated q

def SatisfactionGates {N : Type} [DecidableEq P] (v : VerticalCharge P) (m : Frame P N)
    (c : Court P) (l : Life) (decisions : P → Decision Fact Exit Resource) : Prop :=
  MandatoryFullCollection (v.account c.head) l ∧ RepresentsHumanity m c ∧ ValidConsent (decisions c.head)

/-- The finite ceiling on the debtor's history and the bound on each creature's
tender are distinct premises. Divine status itself supplies no credit receipt. -/
theorem satisfaction_gates_iff {N : Type} [DecidableEq P] (v : VerticalCharge P)
    (m : Frame P N) (c : Court P) (l : Life) (decisions : P → Decision Fact Exit Resource)
    (standing : m.bearer m.divine = v.holder) (divine : DivineNature (m.profile m.divine))
    (creatures : ∀ p, p ≠ v.holder → v.tender p < v.principal)
    (federal : FederalHeadship c) (acted : c.personallyParticipated c.head)
    (cap : ℕ) (limit : LifetimePunitiveCeiling l cap)
    (excess : ((cap + 1 : ℕ) : ℕ∞) ≤ (v.account c.head).assessed 0) :
    SatisfactionGates v m c l decisions ↔ m.Realizes c.head ∧ v.principal ≤ v.tender v.holder ∧
      AccountabilityRequiresPersonalAgency c ∧ ValidConsent (decisions c.head) := by
  have price := full_collection_iff_tender v c.head l cap limit excess
  have agency := personal_agency_iff_participation federal
  constructor
  · rintro ⟨full, ⟨human, members⟩, consent⟩
    have paid := price.mp full
    have same : c.head = v.holder := by
      by_contra other
      exact (creatures _ other).not_ge paid
    exact ⟨⟨⟨standing.trans same.symm, divine⟩, human⟩, same ▸ paid,
      agency.mpr (fun _ => members), consent⟩
  · rintro ⟨⟨⟨owns, _⟩, human⟩, credit, personal, consent⟩
    have same := owns.symm.trans standing
    exact ⟨price.mpr (same ▸ credit), ⟨human, agency.mp personal acted⟩, consent⟩

open DDF.Rivals.IslamicClassicalKalamAndTawhid
open DDF.Reality.GroundAndContingency (Contingent)

/-- The envoy brings the holder's pardon and tenders zero. The sentencing history
and the commission concern that same announcement and its effective date. -/
def envoyCharge (term : ℕ) : VerticalCharge Being where
  holder := .creator
  principal := (familyAccount .infiniteDignity .uncovered).original
  conduct := (familyAccount .infiniteDignity .uncovered).choice
  tender _ := 0
  pardon := some (.creator, term)

def CommissionedRemission (term : ℕ) : Prop :=
  let v := envoyCharge term
  let a := v.account .envoy
  Tawhid exampleCosmos exampleDecrees 0 v.holder ∧ Contingent exampleCosmos.ground .envoy ∧
    VindicatesAsEnvoy v.holder {.envoy} (fun s p => s = v.holder ∧ p = .envoy)
      {.publicSign, .proclaimPardon} ∧
    Being.envoy ≠ v.holder ∧ v.tender .envoy = 0 ∧ a.original = ⊤ ∧ a.satisfied = false ∧
    (∀ cap, ¬ FiniteCapacityProportionality a cap) ∧
    Justice a (finiteTerm term) ∧ ¬ MandatoryFullCollection a (finiteTerm term) ∧
    ∀ t ≥ term, ∀ paid, ¬ Warrant a t paid

theorem commissioned_envoy_with_remission {term : ℕ} (positive : 0 < term) :
    CommissionedRemission term := by
  obtain ⟨unity, _, contingent, mandate⟩ := one_creator_vindicates_a_contingent_envoy
  obtain ⟨inf, uncovered, _, just, _, _, _, _, after, noFull, _⟩ :=
    unatoned_remission_countermodel term positive
  have eqAccount : (envoyCharge term).account .envoy =
      { familyAccount .infiniteDignity .uncovered with remissionAt := (term : ℕ∞) } := by
    simp [envoyCharge, VerticalCharge.account, VerticalCharge.remissionEpoch, familyAccount,
      Ground.gravity, offenseGravity]
  unfold CommissionedRemission
  dsimp only
  rw [eqAccount]
  exact ⟨unity, contingent, mandate, (by decide : Being.envoy ≠ .creator), rfl, inf, uncovered,
    infinite_offense_exceeds_capacity inf, just, noFull, fun t ht => (after t ht).2.2⟩

/-- Only the covenant coordinate need be wounded initially. Any guilt entry,
including full satisfaction and full remission, preserves that very wound. -/
theorem any_settlement_leaves_victim_wound {k : Case P E G A} (r : Record k)
    (hurt : Documents r .covenantFracture) (s : Settlement P) :
    let after := Function.update r .guilt s
    Documents after .covenantFracture ∧ ¬ Addresses after .covenantFracture ∧ ¬ Complete after := by
  intro after
  have unchanged : after .covenantFracture = r .covenantFracture :=
    Function.update_of_ne (by decide) _ _
  have survives : Documents after .covenantFracture := by
    change WoundedAt k _ (after _)
    rw [unchanged]
    exact hurt
  have blocks := wound_excludes_repair .covenantFracture _ survives
  exact ⟨survives, blocks, fun h => blocks (h _)⟩

theorem settlement_requires_victim_delivery {k : Case P E G A} (r : Record k)
    (closed : Complete r) : ∃ receipt ∈ (r .covenantFracture).care.deliveries,
      EffectiveRedress k.crisis.verdict k.crisis.loss receipt ∧
      receipt.deliveredTo = k.crisis.loss.wrong.victim := by
  obtain ⟨receipt, logged, effective⟩ := (closed .covenantFracture).2.1
  exact ⟨receipt, logged, effective, effective .reachesVictim⟩

/-- Actual removal by a sequence of requests from one signer identifies the
holder. This applies separately to each claim in the victim ledger. -/
theorem release_identifies_holder (p : P) (claim : RemedyClaim P E G A Resource)
    (ledger : AccountabilityLedger P E G A Resource) (requests : List (WaiverRequest P E G A Resource))
    (signed : ∀ w ∈ requests, w.signer = p) (owed : claim ∈ ledger.accounts.owed)
    (removed : claim ∉ (hearRequests ledger requests).accounts.owed) : p = claim.wrong.wrong.victim := by
  by_contra other
  exact removed ((self_legislation_preserves_victim_claim p claim other ledger requests signed).2 owed)

/-- A concrete fully funded bearer and a distinct represented person witness the
collection side. The infinite tender is an explicit input to this model. -/
def fundedCharge : VerticalCharge Person where
  holder := .christ
  principal := ⊤
  conduct _ := .refrain
  tender p := if p = .christ then ⊤ else 0
  pardon := none

def participatingCourt : Court Person where
  head := .christ
  representedDescendant p := p = .neighbor
  personallyParticipated _ := True
  guiltyOfOriginal _ := True

theorem funded_bearer_closes_gates (delay : ℕ) :
    SatisfactionGates fundedCharge (incarnation delay) participatingCourt (finiteTerm 0)
      (fun _ => freeDecision 0) ∧
    (∃! p, (incarnation delay).Realizes p) ∧
      ¬ MandatoryFullCollection (fundedCharge.account .neighbor) (finiteTerm 0) := by
  obtain ⟨unique, realizes, _⟩ := chalcedonian_logical_consistency delay
  have limit : LifetimePunitiveCeiling (finiteTerm 0) 0 := by
    intro n
    simp [finite_term_collected]
  have excess (p : Person) : ((0 + 1 : ℕ) : ℕ∞) ≤ (fundedCharge.account p).assessed 0 := by
    simp [Account.assessed, VerticalCharge.account, fundedCharge]
  have creatures (p : Person) (other : p ≠ fundedCharge.holder) :
      fundedCharge.tender p < fundedCharge.principal := by
    change p ≠ .christ at other
    simp [fundedCharge, other]
  have federal : FederalHeadship participatingCourt :=
    fun _ => ⟨fun _ => Or.inl trivial, fun _ => trivial⟩
  have gates := satisfaction_gates_iff fundedCharge (incarnation delay) participatingCourt
    (finiteTerm 0) (fun _ => freeDecision 0) rfl realizes.1.2 creatures federal trivial 0 limit (excess _)
  refine ⟨gates.mpr ⟨realizes, by decide, fun _ _ => trivial, freeDecision_valid 0⟩, unique, ?_⟩
  intro full
  have impossible := (full_collection_iff_tender _ _ _ _ limit (excess .neighbor)).1 full
  exact (by decide : ¬ fundedCharge.principal ≤ fundedCharge.tender .neighbor) impossible

/-- The iff concerns a final, capped history under mandatory collection. The
remission witness uses the same account construction with a distinct payer and
signer. The incident exhibits both dispositions on a single injured dossier. -/
theorem hinge3_satisfaction_conditional_coupling {N : Type} [DecidableEq P]
    (v : VerticalCharge P) (m : Frame P N) (c : Court P) (l : Life)
    (decisions : P → Decision Fact Exit Resource)
    (standing : m.bearer m.divine = v.holder) (divine : DivineNature (m.profile m.divine))
    (capacity : ∀ p, p ≠ v.holder → ∃ budget : ℕ,
      v.tender p ≤ (budget : ℕ∞) ∧ (budget : ℕ∞) < v.principal)
    (federal : FederalHeadship c) (acted : c.personallyParticipated c.head)
    (cap : ℕ) (limit : LifetimePunitiveCeiling l cap)
    (excess : ((cap + 1 : ℕ) : ℕ∞) ≤ (v.account c.head).assessed 0) :
    (SatisfactionGates v m c l decisions ↔ m.Realizes c.head ∧ v.principal ≤ v.tender v.holder ∧
      AccountabilityRequiresPersonalAgency c ∧ ValidConsent (decisions c.head)) ∧
    (c.head ≠ v.holder → ¬ MandatoryFullCollection (v.account c.head) l) ∧
    (∀ t : ℕ, v.remissionEpoch = (t : ℕ∞) ↔ v.pardon = some (v.holder, t)) ∧
    (∀ (claim : RemedyClaim P E G A Resource) (ledger : AccountabilityLedger P E G A Resource)
      (requests : List (WaiverRequest P E G A Resource)),
      (∀ w ∈ requests, w.signer = v.holder) → v.holder ≠ claim.wrong.wrong.victim →
      (claim ∈ (hearRequests ledger requests).accounts.owed ↔ claim ∈ ledger.accounts.owed)) ∧
    (∀ term, 0 < term → CommissionedRemission term) ∧
    ∃ r : Record Incident.dossier, Addresses r .guilt ∧ (r .guilt).posted Incident.dossier.surety = 0 ∧
      (r .guilt).remitted = Incident.dossier.charge ∧ Documents r .covenantFracture ∧
      Documents (course Incident.remedies Incident.injured [.guilt]) .covenantFracture := by
  obtain ⟨r, closes, zero, pardoned, _, _, wound, wound'⟩ := Incident.pardon_and_satisfaction
  have creatures (p : P) (other : p ≠ v.holder) : v.tender p < v.principal := by
    obtain ⟨_, bounded, short⟩ := capacity p other
    exact bounded.trans_lt short
  exact ⟨satisfaction_gates_iff v m c l decisions standing divine creatures federal acted cap limit excess,
    fun other full => (creatures _ other).not_ge ((full_collection_iff_tender _ _ _ _ limit excess).1 full),
    holder_only_remission v, fun claim ledger requests signed other =>
      self_legislation_preserves_victim_claim v.holder claim other ledger requests signed,
    fun _ => commissioned_envoy_with_remission, r, closes, zero, pardoned, wound, wound'⟩

theorem atonement_surety_and_christology_hinge_master (delay : ℕ) {term : ℕ} (positive : 0 < term)
    (c : ConsentedAtonementCase P E G A Fact Exit Resource) (r : Record c.toCase)
    (hurt : Documents r .covenantFracture) (s : Settlement P) (due : ℕ → ℕ) (u d : ℕ → ℚ)
    (saturated : ∀ t, u t = d t) (N outside : ℕ) :
    (Duress c.suretyDecision → ¬ ∃ report, ValidVoluntaryAtonement c report) ∧
    (∃ report, ValidVoluntaryAtonement voluntaryIncident report) ∧
    (CanSettle (Finset.range N) due due term outside ↔
      (term : ℚ) - (selfSurplus u d N + outside) ≤ 0) ∧
    SatisfactionGates fundedCharge (incarnation delay) participatingCourt (finiteTerm 0) (fun _ => freeDecision 0) ∧
    (∃! p, (incarnation delay).Realizes p) ∧
    ¬ MandatoryFullCollection (fundedCharge.account .neighbor) (finiteTerm 0) ∧
    CommissionedRemission term ∧ ¬ Complete (Function.update r .guilt s) := by
  obtain ⟨report, valid, _⟩ := voluntary_four_axis_atonement_realizable
  obtain ⟨funded, unique, excluded⟩ := funded_bearer_closes_gates delay
  exact ⟨coerced_surety_forbids_valid_atonement c, ⟨report, valid⟩,
    ((debt_saturation_forces_outside_surety_iff due u d positive).1 saturated N outside).1,
    funded, unique, excluded, commissioned_envoy_with_remission positive,
    (any_settlement_leaves_victim_wound r hurt s).2.2⟩

def atonementSuretyTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.SURETY.CONSENT"
      sourceNode := .r8_moralObligation
      targetNode := .r9_ultimateTelos
      sourceLawName := (``duress_voids_agreement).toString
      targetConsequenceName := (``coerced_surety_forbids_valid_atonement).toString
      kind := .forbids
      eliminates := ["A coerced surety counted as voluntary"]
      pricesOrShapes := "Both parties must have a usable refusal."
      leavesOpen := "A surety may freely tender credit."
      regime := "Consent tied to each designated role." },
    { bridgeId := "XFER.SURETY.SURPLUS"
      sourceNode := .r2_causalRole
      targetNode := .r8_moralObligation
      sourceLawName := (``dutiful_work_leaves_principal).toString
      targetConsequenceName := (``debt_saturation_forces_outside_surety_iff).toString
      kind := .prices
      eliminates := ["Counting an already owed service twice"]
      pricesOrShapes := "At saturation the outside credit must cover the entire opening balance."
      leavesOpen := "A persistent positive surplus clears finite principal internally."
      regime := "Finite horizons with a common unit of account." },
    { bridgeId := "XFER.SURETY.BEARER"
      sourceNode := .r8_moralObligation
      targetNode := .layer0Ground
      sourceLawName := (``personal_agency_iff_participation).toString
      targetConsequenceName := (``satisfaction_gates_iff).toString
      kind := .shapes
      eliminates := ["A finite envoy covering a charge beyond its tender"]
      pricesOrShapes := "The funded holder acts through the human nature with valid consent."
      leavesOpen := "Having the two profiles alone supplies no payment."
      regime := "Full collection, bounded lifetime collection, and inadequate creaturely credit." },
    { bridgeId := "XFER.SURETY.PARDON"
      sourceNode := .layer0Ground
      targetNode := .r8_moralObligation
      sourceLawName := (``unatoned_remission_countermodel).toString
      targetConsequenceName := (``commissioned_envoy_with_remission).toString
      kind := .leavesOpen
      eliminates := ["Treating an announced pardon as the envoy's own payment"]
      pricesOrShapes := "The holder signs and the contingent envoy proclaims the pardon."
      leavesOpen := "The victim still has a distinct claim to effective redress."
      regime := "Dated remission with full collection relinquished." } ]

theorem atonementSuretyTransfers_verified :
    (atonementSuretyTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    atonementSuretyTransfers.length = 4 ∧
    (∀ id ∈ atonementSuretyTransfers.map ConstraintTransfer.bridgeId,
      ∃ suffix : String, id = "XFER.SURETY." ++ suffix) ∧
    ∀ k : TransferKind, (atonementSuretyTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro id member
    change id ∈ ["XFER.SURETY.CONSENT", "XFER.SURETY.SURPLUS", "XFER.SURETY.BEARER",
      "XFER.SURETY.PARDON"] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ⟨"CONSENT", rfl⟩
    · exact ⟨"SURPLUS", rfl⟩
    · exact ⟨"BEARER", rfl⟩
    · exact ⟨"PARDON", rfl⟩
  · intro k
    cases k <;> decide

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"

end

end DDF.UnifiedReality.MetaphysicsAndTheology.AtonementSuretyAndChristologyHinge
