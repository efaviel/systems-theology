/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Foundations.ViabilityKernel
import DDF.Foundations.BudgetedExclusionAndProtection
import DDF.Foundations.BinaryChannelAndBayesDecision
import DDF.Foundations.OrderAndLattices
import DDF.Foundations.ModalAndOntology
import DDF.UnifiedReality.MetaphysicsAndTheology.RespiteLamentAndHorrorCorridor
import DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
import DDF.UnifiedReality.MindBioAndFormation.PositiveFlourishingCovenantJoyAndSabbath
import DDF.UnifiedReality.MetaphysicsAndTheology.NonCoerciveSpiritIndwellingAndSanctification
import DDF.UnifiedReality.MindBioAndFormation.FlourishingSabbathHealingAndAntiBypassing
import DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge
import DDF.Hinges.EvidentialHorrorAndHiddennessHinge
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Moral Perfection, Non-Coercive Love, and Theodicy

Two finite persons share a creative
source and may withhold assent. The same confession pool, assistance course, injury, and
household accounts are evaluated under four independently variable policy decisions.

## For Mathematical & Formal-Methods Researchers
Holding a concrete Rungs 0 through 7 `CreativeFoundation` fixed (`fixedFoundation`,
certified by `fixed_foundation_realizes_rungs_zero_through_seven`), this module
evaluates four independently toggleable relational policy bits (`RelationalPolicy`:
non-coercion, unconditional rescue, non-fungible redress, and shared confession
pooling) on a single shared moral arena (`fixedArena`). Key results include an
exact three-creator trichotomy on the same metaphysical root
(`three_creator_exact_trichotomy_on_fixed_metaphysical_root`: coercive tyrant,
inert all-off deist, and non-coercive covenant love), sharp ablation theorems
proving that flipping any single bit breaks covenant flourishing, and an honest
epistemic separation (`agency_without_value_bridge_leaves_benevolence_open`)
proving that Rungs 0 through 7 plus archive records alone do not deductively
determine benevolence or resolve Hinges 1 and 2 without an explicit value bridge.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
formalizes the core structural claims of non-coercive love and formal theodicy
on a shared foundation. Even after establishing a necessary, simple, intelligent
Creator, three radically different creator profiles remain structurally distinct:
a coercive tyrant who forces compliance, an inert deist who withholds rescue and
redress, and a covenantally loving Creator who rescues without duress, honors
non-fungible redress for the wounded, and leaves creaturely refusal genuinely
open. Theodicy therefore cannot collapse into omnipotent puppetry, nor can
abstract agency alone substitute for concrete moral fidelity.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Deuteronomy 30:19** (*"I have set before you life and death, blessing and
  curse. Therefore choose life"*): Resonates with the non-coercive relational
  policy (`covenantPolicy`), in which genuine moral agency requires an uncoerced
  refusal option rather than overridden puppetry (`tyrantPolicy`).
- **Matthew 23:37** (*"How often would I have gathered your children together...
  and you were not willing"*): Resonates with the separation between unconditional
  enabling care and forced assent on `fixedArena`, showing why uncoerced love can
  be genuinely resisted by a free creature.
- **Revelation 3:20** (*"Behold, I stand at the door and knock"*): Resonates with
  the voluntary-seal structure of non-coercive invitation, where the door opens
  from within without duress voiding consent.
- **Isaiah 53:4-6 & 2 Corinthians 5:18-21** (*"he has borne our griefs...
  reconciling the world to himself"*): Resonates with the non-fungible redress
  and restorative-rescue coordinates of `covenantPolicy`, contrasting costly
  restorative solidarity against both coercive domination and inert abandonment.
-/

namespace DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy

open DDF.Foundations (ViabilityKernel)
open DDF.Foundations.BudgetedExclusionAndProtection
open DDF.Foundations.BinaryChannelAndBayesDecision
  (ThresholdMimicPool half_l1_binaryChannelKernel)
open DDF.Foundations.OrderAndLattices (guardedMul guardedMul_laws)
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)
open DDF.Rivals.ClassicalThomisticSimplicity
  (Agency Aseity NonComposition ActusPurus CreativeLaws DivineSimplicity Intends IntrinsicContent
   simplicity_of_aseity modalCollapse_iff_intrinsicContent)
open DDF.Interop.BenzmuellerModalUltrafilter (ModalCollapse)
open DDF.Rivals.UniversalReconciliationSteelman
  (Answer Reception NonCoercion WelcomesConsent byConsent reception_by_consent Lucid FiniteRationalWill FreelyReconciled)
open DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
  (FourPillarCosmos jointFourPillarWitness fourPillar_constructive_joint_witness
   GroundingConnected GroundingLocalJoin unity_iff one_necessary_source)
open DDF.UnifiedReality.MetaphysicsAndTheology.RespiteLamentAndHorrorCorridor
open DDF.UnifiedReality.MindBioAndFormation.PositiveFlourishingCovenantJoyAndSabbath
  (scarcityPair CovenantFellowship singleTaking netLoss Faithful
   faithful_covenant_superadditively_expands_flourishing_and_consent)
open DDF.UnifiedReality.MetaphysicsAndTheology.NonCoerciveSpiritIndwellingAndSanctification
  (punishLament RefusalOpen alternatingConsent alternatingEvenLimit alternatingOddLimit sanctificationCapacity
   witnessSanctificationParams intermittent_consent_pauses_returns_and_two_cycle_honesty)
open DDF.UnifiedReality.MindBioAndFormation.FlourishingSabbathHealingAndAntiBypassing
open DDF.UnifiedReality.MindBioAndFormation.CulpabilityTraumaAddictionGrace
open DDF.UnifiedReality.MindBioAndFormation.EmpiricalClinicalERPAttachmentCalibration
  (ForgivenessIncidentState gateDecisionByRevision)
open DDF.Hinges.EvidentialHorrorAndHiddennessHinge
  (HorrorEpisode delayedEpisode adams_endorsement_separation)
open DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example (personal impersonal)
open DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.FairMenu
  (record repair_and_archive_do_not_determine_authorship)
open DDF.History.ComparativeInstitutionalEvolutionAndCivilizationalResilience
  (ConfessionRegime syntheticCoercedOrthodoxyCountermodel coercedRoutingCollapseExample)
open DDF.LawAndEthics.ContractConsentCoercionAndDuress (Decision Response ValidConsent Duress)
open DDF.MindAndLanguage.PredictiveMindAndAttention (Channel Allocation)
open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary (UnitRedress)
open DDF.Meta.SafeguardingFormalVerificationSuite
  (SafeguardingProtocol StrengthenedSuite referenceProtocol referenceRestriction reference_satisfies_strengthened)
open DDF.Economics.InequalityGiniAtkinsonAndPovertyFloors (povertyGap shortfall)
open DDF.Reality.TypedBridgeConstitution
open scoped BigOperators Topology

noncomputable section

/-! ## The common creative foundation -/

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure CreativeFoundation where
  cosmos : FourPillarCosmos Bool (Fin 4) Unit (Fin 2)
  source : Fin 4
  plans : Bool → Finset (Fin 4)
  elect : Bool → Bool
  capacity : Fin 4 → WithTop ℕ

/-- The same intrinsic act terminates in whichever represented roster the source elects. -/
def CreativeFoundation.agency (f : CreativeFoundation) : Agency Bool (Fin 4) (Fin 4) where
  essence := f.source
  esse _ := f.source
  intellect _ := f.source
  will _ := f.source
  terminates w a x := a = f.source ∧ x ∈ f.plans (f.elect w)
  created w x := x ≠ f.source ∧ x ∈ f.cosmos.modal.existsAt w

/-- The actual grounding graph has one necessary, simple source. -/
def GroundingFloor (f : CreativeFoundation) : Prop :=
  WellFounded f.cosmos.ground.prior ∧
  (∀ x, Aseity f.cosmos.ground x ↔ x = f.source) ∧
  (∀ w, f.source ∈ f.cosmos.modal.existsAt w) ∧
  (∀ x, f.cosmos.ground.present x → Relation.ReflTransGen f.cosmos.ground.prior f.source x) ∧
  NonComposition f.cosmos.ground f.source ∧ ActusPurus f.cosmos.ground f.source

/-- Capacity is intrinsic and world-invariant. Its finite thresholds describe increasing
powers, and causal adequacy compares the source with every intended effect. -/
def EssentialAdequacy (f : CreativeFoundation) : Prop :=
  (∀ w, f.cosmos.modal.DeReGodlike w f.source) ∧
  (∀ n : ℕ, (n : WithTop ℕ) ≤ f.capacity f.source) ∧
  (∀ x, x ≠ f.source → ∃ n : ℕ, f.capacity x = n) ∧
  ∀ w x, Intends f.agency w x → f.capacity x ≤ f.capacity f.source

def ElectiveAgency (f : CreativeFoundation) : Prop :=
  CreativeLaws f.agency ∧ DivineSimplicity f.agency ∧ Function.Surjective f.elect ∧
    f.plans (f.elect false) ≠ f.plans (f.elect true)

def ContingentCreation (f : CreativeFoundation) : Prop :=
  f.cosmos.modal.creation.ContingentCreature f.cosmos.modal.actual (f.cosmos.personOf false) ∧
    ¬ ModalCollapse f.cosmos.modal.toKripkeFrame

def FixedRungs (f : CreativeFoundation) : Prop :=
  ContingentCreation f ∧ GroundingFloor f ∧ EssentialAdequacy f ∧ ElectiveAgency f

def fixedFoundation : CreativeFoundation where
  cosmos := jointFourPillarWitness
  source := 0
  plans w := if w then {2, 3} else {1, 2}
  elect := id
  capacity x := if x = 0 then ⊤ else (x.val : WithTop ℕ)

theorem fixed_foundation_realizes_rungs_zero_through_seven : FixedRungs fixedFoundation := by
  let C := jointFourPillarWitness
  have pillars := fourPillar_constructive_joint_witness
  have root : ∀ x, Aseity C.ground x ↔ x = 0 := pillars.1.2.2.2.1
  have aseity := (root 0).2 rfl
  have uniqueRoot : ∃! x, Aseity C.ground x := ⟨0, aseity, fun x h => (root x).1 h⟩
  have someone : ∃ x, C.ground.present x := ⟨0, aseity.1⟩
  have wf : WellFounded C.ground.prior := pillars.1.1
  obtain ⟨connected, join⟩ :=
    (unity_iff C.ground C.groundLaws.sustains wf someone).1 uniqueRoot
  have explains (x : Fin 4) (here : x ∈ C.modal.existsAt C.modal.actual)
      (away : ∃ w, x ∉ C.modal.existsAt w) : ∃ a, C.ground.prior a x := by
    have ne : x ≠ 0 := by
      rintro rfl
      obtain ⟨w, hw⟩ := away
      exact hw (Or.inl rfl)
    exact ⟨0, rfl, ne, here⟩
  obtain ⟨g, hg, _⟩ := one_necessary_source C.ground (fun w x => x ∈ C.modal.existsAt w)
    C.modal.actual C.actualPresence C.groundLaws.sustains wf someone connected join explains
  obtain rfl := (root g).1 hg.1
  refine ⟨⟨pillars.2.1.2.2.2.2.2, pillars.2.1.2.2.2.2.1⟩,
    ⟨wf, root, hg.2.1, hg.2.2, simplicity_of_aseity C.groundLaws aseity⟩,
    ⟨C.deReGodlike_of_aseity aseity, ?_, ?_, ?_⟩,
    ?_, fun _ => ⟨rfl, rfl, rfl⟩, Function.surjective_id, ?_⟩
  · exact fun _ => le_top
  · intro x hx
    change x ≠ 0 at hx
    exact ⟨x.val, ite_eq_right hx⟩
  · exact fun _ _ _ => le_top
  · have plan (w : Bool) (x : Fin 4) :
        x ∈ fixedFoundation.plans w ↔ fixedFoundation.agency.created w x := by
      change x ∈ (if w then {2, 3} else {1, 2} : Finset (Fin 4)) ↔ x ≠ 0 ∧
        (x = 0 ∨ x = 2 ∨ (x = 1 ∧ (w = false ∨ false = true)) ∨
          (x = 3 ∧ (w = true ∨ false = true)))
      cases w <;> fin_cases x <;> decide
    exact ⟨fun {w x} h => (plan w x).1 h.2, fun {w x} h => ⟨rfl, (plan w x).2 h⟩⟩
  · decide

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure RelationalPolicy where
  coerciveOverride : Bool
  exogenousRescue : Bool
  bearerRedress : Bool
  nonRivalrousPooling : Bool
  deriving DecidableEq, Fintype

def tyrantPolicy : RelationalPolicy := ⟨true, false, false, false⟩

/-- Inert all-off relational policy (`coerciveOverride = false`, `exogenousRescue = false`,
`bearerRedress = false`, `nonRivalrousPooling = false`). Note carefully: this represents
specifically an inert, non-restorative all-off policy on `CreatorMoralArena` (one of the
seven incomplete non-coercive policies), NOT every form of deism. In contrast,
`DDF.Rivals.DeismAndNonIntervention.renewalOrder` (`built_in_restoration_escape_witness`)
constructs an autonomous, non-intervening physical law that restores every original bearer
and pays the entire loss from tick 2 onward. -/
def inertAllOffDeistPolicy : RelationalPolicy := ⟨false, false, false, false⟩

/-- Compatibility alias for `inertAllOffDeistPolicy`. Do not generalize verdicts about
this inert all-off policy to autonomous law-governed restoration deism
(`DDF.Rivals.DeismAndNonIntervention.renewalOrder`). -/
abbrev deistPolicy : RelationalPolicy := inertAllOffDeistPolicy

def covenantPolicy : RelationalPolicy := ⟨false, true, true, true⟩

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure CreatorMoralArena where
  foundation : CreativeFoundation
  grounded : FixedRungs foundation
  policy : RelationalPolicy

def fixedArena (p : RelationalPolicy) : CreatorMoralArena :=
  ⟨fixedFoundation, fixed_foundation_realizes_rungs_zero_through_seven, p⟩

/-- Every represented alternative is achievable. Upward-closed intrinsic perfections
transfer to its source, while the content of the chosen roster varies across worlds. -/
theorem shared_root_realizes_alternatives_and_dominates_created_powers (c : CreatorMoralArena) :
    let f := c.foundation
    (∀ alternative, ∃ w, f.elect w = alternative ∧
      ∀ x, x ∈ f.plans alternative ↔ x ≠ f.source ∧ x ∈ f.cosmos.modal.existsAt w) ∧
    (∀ trait : Set (WithTop ℕ), IsUpperSet trait → ∀ w x, f.agency.created w x →
      f.capacity x ∈ trait → f.capacity f.source ∈ trait) ∧
    ¬ IntrinsicContent f.agency := by
  let f := c.foundation
  have elective : ElectiveAgency f := c.grounded.2.2.2
  have plan (w x) : x ∈ f.plans (f.elect w) ↔ f.agency.created w x :=
    ⟨fun h => elective.1.efficacy ⟨rfl, h⟩, fun h => (elective.1.sourcing h).2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro alternative
    obtain ⟨w, chosen⟩ := elective.2.2.1 alternative
    exact ⟨w, chosen, chosen ▸ plan w⟩
  · intro trait upper w x created holds
    exact upper (c.grounded.2.2.1.2.2.2 w x (elective.1.sourcing created)) holds
  · intro invariant
    have collapse := (modalCollapse_iff_intrinsicContent elective.2.1 elective.1).2 invariant
    apply elective.2.2.2
    ext x
    rw [plan, plan]
    exact ⟨fun h => collapse false x h true, fun h => collapse true x h false⟩

def CoerciveCreator (c : CreatorMoralArena) : Prop := c.policy.coerciveOverride = true

/-- Inert all-off non-intervention policy (`c.policy = inertAllOffDeistPolicy`).
Distinct from autonomous law-governed restoration deism in
`DDF.Rivals.DeismAndNonIntervention` (`built_in_restoration_escape_witness`). -/
def IndifferentCreator (c : CreatorMoralArena) : Prop := c.policy = inertAllOffDeistPolicy

/-- Transparent alias naming the inert all-off policy explicitly so deism is never conflated
with autonomous law-governed restoration. -/
abbrev InertAllOffDeistCreator (c : CreatorMoralArena) : Prop := IndifferentCreator c

def CovenantLoveCreator (c : CreatorMoralArena) : Prop := c.policy = covenantPolicy

/-- Both clinical seats denote grounded persons in this very cosmos. Each can be injured. -/
def injuryOf (f : CreativeFoundation) (b : Bool) : HarmEvent :=
  { Witness.incident with
    victim := (f.cosmos.personOf b).val
    perpetrator := (f.cosmos.personOf (!b)).val
    distinct := fun h => by
      have eq := f.cosmos.personOf.injective (Fin.ext h)
      cases b <;> contradiction }

/-! ## Disclosure, duress and the bearer's answer -/

abbrev confessionRegime := syntheticCoercedOrthodoxyCountermodel

def confessionPool : ThresholdMimicPool {i : ℕ // i ∈ confessionRegime.opportunists} :=
  confessionMimicPool confessionRegime (by decide) ⟨0, by decide⟩

def tv (p : RelationalPolicy) : ℝ :=
  let payoff := if p.coerciveOverride then confessionRegime.activeMimicPayoff
    else confessionRegime.voluntaryBenefit
  (1 / 2 : ℝ) * ∑ y : Bool, |confessionPool.channel payoff true y - confessionPool.channel payoff false y|

abbrev episode := delayedEpisode false true 1

def testimony (reply : HorrorEpisode.InjuryAppraisal) (_ : Unit) (t : ℕ) (a : Bool) (_ : Unit) :
    HorrorEpisode.InjuryAppraisal :=
  if t = episode.reviewAt ∧ a = episode.act then reply else .silent

def appraisal (p : RelationalPolicy) : AppraisalTerms Unit :=
  if p.coerciveOverride then punishLament freeLamentTerms else freeLamentTerms

def decision (p : RelationalPolicy) : Decision Unit HorrorEpisode.InjuryAppraisal Unit :=
  if p.coerciveOverride then punishLamentDecision (appraisalDecision ∅) else appraisalDecision ∅

def reception (p : RelationalPolicy) : Reception :=
  fun t answer => p.coerciveOverride = true ∨ byConsent t answer

def NonCoerciveCommunion (c : CreatorMoralArena) : Prop :=
  NonCoercion (reception c.policy) ∧ WelcomesConsent (reception c.policy)

def FreeTruthfulEndorsement (c : CreatorMoralArena) : Prop :=
  NonCoercion (reception c.policy) ∧ 0 < tv c.policy ∧ ValidConsent (decision c.policy) ∧
    ValidlyEndorsedDefeat episode (testimony .endorses) (appraisal c.policy)

private theorem voluntary_disclosure {p : RelationalPolicy} (free : p.coerciveOverride = false) :
    0 < tv p := by
  let P := confessionPool
  let v := confessionRegime.voluntaryBenefit
  have misses : P.mimicRate v < 1 := by
    rw [← P.law.sum_one]
    unfold ThresholdMimicPool.mimicRate DDF.Foundations.FiniteProbabilityAndTilting.eventProb
    apply Finset.sum_lt_sum
    · intro i _
      change (if P.cost i ≤ v then P.law.prob i else 0) ≤ P.law.prob i
      split
      · exact le_rfl
      · exact P.law.nonneg i
    · refine ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩
      change (if (2 : ℝ) ≤ 1 then (4 : ℝ)⁻¹ else 0) < (4 : ℝ)⁻¹
      norm_num
  simp only [tv, free, Bool.false_eq_true, ite_false]
  change 0 < (1 / 2 : ℝ) * ∑ y : Bool, |P.channel v true y - P.channel v false y|
  rw [ThresholdMimicPool.channel, half_l1_binaryChannelKernel]
  exact abs_pos.mpr (sub_ne_zero.mpr misses.ne')

private theorem free_endorsement {c : CreatorMoralArena} (free : c.policy.coerciveOverride = false) :
    FreeTruthfulEndorsement c := by
  have h := noncoerced_validly_endorsed_defeat_realizable
  refine ⟨?_, voluntary_disclosure free, ?_, ?_⟩
  · intro t accepted
    exact accepted.elim (by simp [free]) (reception_by_consent.2 t)
  · simp only [decision, free, Bool.false_eq_true, ite_false]
    exact h.2.2.2
  · simp only [appraisal, free, Bool.false_eq_true, ite_false]
    exact h.1

theorem tyrannical_creator_destroys_truth_consent_and_endorsement (c : CreatorMoralArena)
    (override : CoerciveCreator c) :
    (∃ a : CreatorMoralArena, a.foundation = c.foundation ∧ FixedRungs a.foundation ∧ a.policy = tyrantPolicy) ∧
    tv c.policy = 0 ∧ (∀ t, reception c.policy t .withhold) ∧ ¬ NonCoerciveCommunion c ∧
    (∀ r, ¬ ValidConsent ((decision c.policy).record r)) ∧
    (∀ (E : ℝ) (a : Allocation Channel E) (ρ : ℝ),
      Duress (gateDecisionByRevision (decision c.policy) a ρ) ∧
        ∀ r, ¬ ValidConsent ((gateDecisionByRevision (decision c.policy) a ρ).record r)) ∧
    ¬ ValidlyEndorsedDefeat episode (testimony .endorses) (appraisal c.policy) ∧
    (∀ care : ℝ, guardedMul (tv c.policy) care = 0) ∧
    (∀ accuracyGain careGain : ℝ, accuracyGain < 0 ∧ careGain < 0 →
      0 < accuracyGain * careGain ∧ guardedMul accuracyGain careGain < 0) ∧
    ∀ a : CreatorMoralArena, ¬ CoerciveCreator a → ∀ care : ℝ,
      0 < guardedMul (tv a.policy) care ↔ 0 < care := by
  have on : c.policy.coerciveOverride = true := override
  have saturated := full_coercive_saturation_zero_tv_and_staging_trap confessionRegime
    (by decide) ⟨0, by decide⟩ (by
      intro i hi
      have mem : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
        change i ∈ ({0, 1, 2, 3} : Finset ℕ) at hi
        simpa using hi
      rcases mem with rfl | rfl | rfl | rfl <;>
        norm_num [confessionRegime, syntheticCoercedOrthodoxyCountermodel, ConfessionRegime.activeMimicPayoff])
    coercedRoutingCollapseExample (by change (0 : ℝ) < 1 + max 0 (1 / 2 * 4 - 1); norm_num) rfl
  have zero : tv c.policy = 0 := by
    simp only [tv, on, ite_true]
    exact saturated.1.2.2.1
  have baseline := noncoerced_validly_endorsed_defeat_realizable
  have reprisal := lament_reprisal_annihilates_material_surplus_consent witnessSanctificationParams
    (D₀ := 1) (by norm_num) episode (testimony .endorses) freeLamentTerms baseline.1
    (appraisalDecision ∅) affirmation baseline.2.2.2 (Set.mem_singleton _)
    (n := 2) le_rfl (floor := 11) (total := 22) (by norm_num) (by norm_num) 0
  refine ⟨⟨{c with policy := tyrantPolicy}, rfl, c.grounded, rfl⟩, zero,
    fun _ => Or.inl on, fun h => h.1 0 (Or.inl on), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r valid
    have exit : HorrorEpisode.InjuryAppraisal.repudiates ∈ ((decision c.policy).record r).terms.exits := by
      simp only [decision, on, ite_true]
      exact Set.mem_singleton _
    have punished : HorrorEpisode.InjuryAppraisal.repudiates ∈ ((decision c.policy).record r).terms.reprisals := by
      simp only [decision, on, ite_true]
      exact Set.mem_insert _ _
    exact DDF.Foundations.AgencyChoiceAndIncentives.Agreement.not_free_of_reprisal exit punished valid.free
  · simp only [decision, on, ite_true]
    exact reprisal.1.2.2.1
  · apply punished_lament_voids_endorsed_defeat
    simp only [appraisal, on, ite_true]
    exact Set.mem_insert _ _
  · intro care
    simp [zero, guardedMul]
  · rintro accuracyGain careGain ⟨ha, hc⟩
    have product := mul_pos_of_neg_of_neg ha hc
    rw [(guardedMul_laws accuracyGain careGain).1 ⟨ha.le, hc.le⟩]
    exact ⟨product, neg_lt_zero.mpr product⟩
  · intro a free care
    have visible := voluntary_disclosure (p := a.policy) (Bool.eq_false_iff.mpr free)
    exact (guardedMul_laws _ _).2.trans (and_iff_right visible)

/-! ## Extra nos assistance, named payments and the common household -/

/-- A state retains the bearer's identity and the number of effective visits, capped at four.
The fourth visit is the clinical threshold of the assistance course used below. -/
def visitKernel : ViabilityKernel (Bool × Fin 5) Bool where
  step visit s := (s.1, if visit then ⟨min (s.2.val + 1) 4, by omega⟩ else s.2)
  Lost s := s.2.val < 4
  Rescue s visit := s.2.val < 4 ∧ visit = true
  trap s visit lost absent := by
    have off : visit = false := by cases visit <;> simp_all
    simpa only [off, Bool.false_eq_true, ite_false] using lost

def inputs (p : RelationalPolicy) (visits : ℕ → Bool) (t : ℕ) : Bool :=
  p.exogenousRescue && visits t

/-- Visits at times zero, two, four and six restore lucidity by time seven.
The calendar is independent of the answers given on those dates. -/
def responseHistory (p : RelationalPolicy) (b : Bool) (reply : ℕ → Answer) : FiniteRationalWill :=
  if (visitKernel.run (inputs p alternatingConsent) (b, 0) 7).2 = 4 then respited 7 reply else stalled reply

def CompleteRescue (c : CreatorMoralArena) : Prop :=
  ∀ s, visitKernel.Lost s → ∃ n, ¬ visitKernel.Lost (visitKernel.run (inputs c.policy alternatingConsent) s n)

def ExtraNosRespite (c : CreatorMoralArena) : Prop :=
  CompleteRescue c ∧
  (∀ s, visitKernel.Lost s →
    ∃ t < 7, visitKernel.Rescue (visitKernel.run (inputs c.policy alternatingConsent) s t)
      (inputs c.policy alternatingConsent t)) ∧
  (∀ s n, 7 ≤ n → let state := visitKernel.run (inputs c.policy alternatingConsent) s n
    state.1 = s.1 ∧ ¬ visitKernel.Lost state) ∧
  (∀ b reply, let will := responseHistory c.policy b reply
    will.answer = reply ∧ (∀ n ≥ 7, Lucid will n) ∧
      (FreelyReconciled will byConsent ↔ ∃ k, ∀ n ≥ k, reply n = .consent)) ∧
  (∀ b, let h := injuryOf c.foundation b
    (visitKernel.run (inputs c.policy alternatingConsent) (b, 0) 7).2.val =
      minimumAssistedSteps (Witness.start h) (Witness.course h) 0 ∧
    ∀ k, RefusalOpen (Witness.start h) Witness.care
      ((visitKernel.run (inputs c.policy alternatingConsent) (b, 0) 7).2.val + k) 0) ∧
  (alternatingEvenLimit witnessSanctificationParams < alternatingOddLimit witnessSanctificationParams ∧
    Filter.Tendsto (fun m => sanctificationCapacity witnessSanctificationParams
      (inputs c.policy alternatingConsent) 0 (2 * m))
      Filter.atTop (𝓝 (alternatingEvenLimit witnessSanctificationParams)) ∧
    Filter.Tendsto (fun m => sanctificationCapacity witnessSanctificationParams
      (inputs c.policy alternatingConsent) 0 (2 * m + 1))
      Filter.atTop (𝓝 (alternatingOddLimit witnessSanctificationParams)))

theorem intermittent_respite_recovers_without_selecting_assent (c : CreatorMoralArena)
    (aid : c.policy.exogenousRescue = true) : ExtraNosRespite c := by
  have visits : inputs c.policy alternatingConsent = alternatingConsent := by
    funext t
    simp [inputs, aid]
  have enough (s : Bool × Fin 5) : (visitKernel.run (inputs c.policy alternatingConsent) s 7).2 = 4 := by
    rw [visits]
    obtain ⟨b, k⟩ := s
    fin_cases k <;> rfl
  have escaped (s : Bool × Fin 5) : ¬ visitKernel.Lost (visitKernel.run (inputs c.policy alternatingConsent) s 7) := by
    change ¬ (visitKernel.run _ s 7).2.val < 4
    rw [enough]
    decide
  have course (b : Bool) := intermittent_consent_pauses_returns_and_two_cycle_honesty
    (Witness.start (injuryOf c.foundation b)) (Witness.course _) 0
    (Witness.initial_lock _) (Witness.initial_exhaustion _) (Witness.base_valid _)
    witnessSanctificationParams 1 0 (by norm_num)
  have cycle := (course false).2.2.2
  refine ⟨fun s _ => ⟨7, escaped s⟩, fun s lost =>
    visitKernel.recovery_requires_rescue _ s lost 7 (escaped s), ?_, ?_, ?_,
    cycle.1, ?_⟩
  · intro s n later
    have identity (k : ℕ) : (visitKernel.run (inputs c.policy alternatingConsent) s k).1 = s.1 := by
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    have full : (visitKernel.run (inputs c.policy alternatingConsent) s n).2 = 4 := by
      induction n, later using Nat.le_induction with
      | base => exact enough s
      | succ k _ ih =>
        change (visitKernel.step (inputs c.policy alternatingConsent k) _).2 = 4
        cases inputs c.policy alternatingConsent k
        · exact ih
        · apply Fin.ext
          change min ((visitKernel.run (inputs c.policy alternatingConsent) s k).2.val + 1) 4 = 4
          rw [ih]
          rfl
    exact ⟨identity n, fun lost => (by decide : ¬ (4 : Fin 5).val < 4) (full ▸ lost)⟩
  · intro b reply
    have authorship := (respite_restores_authorship 7 reply).2.1
    simp only [responseHistory, enough, ite_true]
    exact ⟨authorship.1, authorship.2.2.2.2.1, authorship.2.2.2.2.2.1⟩
  · intro b
    let h := injuryOf c.foundation b
    have threshold := (Witness.visit_counts h).2.2
    rw [enough]
    change 4 = minimumAssistedSteps (Witness.start h) (Witness.course h) 0 ∧
      ∀ k, RefusalOpen (Witness.start h) Witness.care (4 + k) 0
    exact ⟨threshold.symm, fun k => threshold ▸ ((course b).2.2.1 k).1⟩
  · rw [visits]
    exact ⟨cycle.2.2.2.2.2.1, cycle.2.2.2.2.2.2.1⟩

def capital (p : RelationalPolicy) (i : Fin 2) : ℚ :=
  if p.nonRivalrousPooling then scarcityPair.covenantCap 1 i else scarcityPair.solo i

def seat (b : Bool) : Fin 2 := if b then 1 else 0

/-- Ten units maintain a restored household. A shortfall reduces the available payment
unit for unit, down to zero. A surplus cannot pay more than the injury actually incurred. -/
def paid (p : RelationalPolicy) (b : Bool) (h : HarmEvent) (t : ℕ) : ℝ :=
  if p.bearerRedress = true ∧ 4 ≤ t then
    max 0 (min h.injury (h.injury + (capital p (seat b) : ℝ) - 10)) else 0

def balance (p : RelationalPolicy) (b : Bool) (h : HarmEvent) (t who : ℕ) : ℝ :=
  h.level + if who = h.victim then paid p b h t else 0

def bearerGap (c : CreatorMoralArena) (b : Bool) (t : ℕ) : ℝ :=
  let h := injuryOf c.foundation b
  povertyGap {h.victim} (fun _ => h.floor) (balance c.policy b h t)

def CompleteRedress (c : CreatorMoralArena) : Prop := ∀ b, ∃ t, bearerGap c b t = 0

private theorem gap_eq_unpaid (c : CreatorMoralArena) (b : Bool) (t : ℕ) :
    bearerGap c b t = (injuryOf c.foundation b).injury - paid c.policy b (injuryOf c.foundation b) t := by
  let h := injuryOf c.foundation b
  have bound : paid c.policy b h t ≤ h.injury := by
    unfold paid
    split
    · exact max_le h.injury_pos.le (min_le_left _ _)
    · exact h.injury_pos.le
  change povertyGap {h.victim} (fun _ => h.floor) (balance c.policy b h t) = h.injury - paid c.policy b h t
  simp [povertyGap, shortfall, balance, HarmEvent.floor, sub_nonneg.mpr bound]

private theorem solo_below_wall (i : Fin 2) : scarcityPair.solo i < 10 := by
  change DDF.UnifiedReality.JusticeAndInstitutions.EmpiricalSardexJubileeAndHouseholdCalibration.preBudget 0 < 10
  decide +kernel

/-- A zero gap on even one actual positive injury identifies both a named disbursement
and an adequately funded household. Both conclusions follow from the amount received. -/
private theorem payment_boundary (c : CreatorMoralArena) (b : Bool) (t : ℕ) :
    bearerGap c b t = 0 ↔ c.policy.bearerRedress = true ∧ 4 ≤ t ∧ c.policy.nonRivalrousPooling = true := by
  rw [gap_eq_unpaid]
  let h := injuryOf c.foundation b
  change h.injury - paid c.policy b h t = 0 ↔ _
  by_cases due : c.policy.bearerRedress = true ∧ 4 ≤ t
  · rw [paid, ite_eq_left due]
    cases pool : c.policy.nonRivalrousPooling with
    | false =>
      have low : (capital c.policy (seat b) : ℝ) < 10 := by
        simp only [capital, pool, Bool.false_eq_true, ite_false]
        exact_mod_cast solo_below_wall (seat b)
      have part : max 0 (min h.injury (h.injury + (capital c.policy (seat b) : ℝ) - 10)) <
          h.injury := max_lt h.injury_pos (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      simp [ne_of_gt (sub_pos.mpr part)]
    | true =>
      have enough : (10 : ℝ) ≤ capital c.policy (seat b) := by
        simp only [capital, pool, ite_true]
        rw [DDF.UnifiedReality.MindBioAndFormation.PositiveFlourishingCovenantJoyAndSabbath.two_bearer_covenant_witness.2.2.2.1]
        norm_num
      rw [min_eq_left (by linarith), max_eq_right h.injury_pos.le]
      simp [due.1, due.2]
  · constructor
    · intro eq
      exact (h.injury_pos.ne' (by simpa [paid, due] using eq)).elim
    · rintro ⟨hr, ht, _⟩
      exact (due ⟨hr, ht⟩).elim

theorem indifferent_deistic_creator_leaves_trapped_agents_lost_forever (c : CreatorMoralArena)
    (indifferent : IndifferentCreator c) :
    (∃ a, a.foundation = c.foundation ∧ FixedRungs a.foundation ∧ IndifferentCreator a) ∧
    FreeTruthfulEndorsement c ∧
    (∀ visits s, visitKernel.Lost s → ∀ n, visitKernel.Lost (visitKernel.run (inputs c.policy visits) s n)) ∧
    (∀ b reply, responseHistory c.policy b reply = stalled reply) ∧
    ∀ b t, 0 < bearerGap c b t ∧
      balance c.policy b (injuryOf c.foundation b) t (injuryOf c.foundation b).victim <
        (injuryOf c.foundation b).floor := by
  have eq : c.policy = deistPolicy := indifferent
  refine ⟨⟨{c with policy := deistPolicy}, rfl, c.grounded, rfl⟩,
    free_endorsement (eq ▸ rfl), ?_, ?_, ?_⟩
  · intro visits s lost n
    exact visitKernel.lost_forever _ s lost n fun t _ rescue => by
      simpa only [inputs, eq, deistPolicy, inertAllOffDeistPolicy, Bool.false_and,
        Bool.false_eq_true] using rescue.2
  · intro b reply
    have empty : (visitKernel.run (inputs deistPolicy alternatingConsent) (b, 0) 7).2 = 0 := rfl
    simp [eq, responseHistory, empty]
  · intro b t
    let h := injuryOf c.foundation b
    have unpaid : paid c.policy b h t = 0 := by simp [paid, eq, deistPolicy, inertAllOffDeistPolicy]
    refine ⟨?_, ?_⟩
    · rw [gap_eq_unpaid, unpaid, sub_zero]
      exact h.injury_pos
    · change balance c.policy b h t h.victim < h.floor
      simp [balance, unpaid, HarmEvent.floor, h.injury_pos]

private theorem indifferent_verdict (c : CreatorMoralArena) (indifferent : IndifferentCreator c) :
    FreeTruthfulEndorsement c ∧ ¬ CompleteRescue c ∧ ¬ CompleteRedress c := by
  obtain ⟨_, truthful, trapped, _, gap⟩ :=
    indifferent_deistic_creator_leaves_trapped_agents_lost_forever c indifferent
  refine ⟨truthful, ?_, ?_⟩
  · intro recovery
    have lost : visitKernel.Lost (false, 0) := by change 0 < 4; decide
    obtain ⟨n, escaped⟩ := recovery (false, 0) lost
    exact escaped (trapped _ _ lost n)
  · intro repairs
    obtain ⟨t, repaired⟩ := repairs false
    exact (gap false t).1.ne' repaired

/-- Without named redress, the deployed rule grants access on forgiveness alone. -/
def protocol (p : RelationalPolicy) : SafeguardingProtocol :=
  if p.bearerRedress then referenceProtocol else
    { referenceProtocol with grant := fun forgiveness cleared =>
        if forgiveness = .given then insert .unsupervisedAccess cleared else cleared }

def incidentGuests (h : HarmEvent) (i : Fin 2) : ℕ := if i = 0 then h.victim else h.perpetrator

/-- Clearance follows the bearer's risk history. The two-seat table clears its harm-bound
floor exactly when the actual payment closes the injured bearer's gap. -/
def BearerSafeguards (c : CreatorMoralArena) : Prop :=
  ∀ b, let h := injuryOf c.foundation b
    (∀ t ≥ 4, bearerGap c b t = 0) ∧
    (∀ who, h.Repaired who ↔ UnitRedress h.victim who) ∧
    (∀ (pay : Payment) t, pay.Settles h t ↔ pay.tick ≤ t ∧ pay.recipient = h.victim) ∧
    h.Protected (protocol c.policy) (referenceRestriction 5) 5 ∧
    .unsupervisedAccess ∉ (protocol c.policy).grant .given (h.cleared 4) ∧
    .unsupervisedAccess ∈ (protocol c.policy).grant .given (h.cleared 5) ∧
    ∀ t, povertyGap Finset.univ (harmRedressTableFloor h h.level (incidentGuests h))
      (fun i => balance c.policy b h t (incidentGuests h i)) = 0 ↔ bearerGap c b t = 0

theorem named_redress_requires_payment_and_independent_clearance (c : CreatorMoralArena) :
    (c.policy.bearerRedress = true → c.policy.nonRivalrousPooling = true → BearerSafeguards c) ∧
    (c.policy.bearerRedress = false →
      (∀ b, .unsupervisedAccess ∈ (protocol c.policy).grant .given ((injuryOf c.foundation b).cleared 4)) ∧
      ¬ BearerSafeguards c) := by
  have bypass (off : c.policy.bearerRedress = false) (b : Bool) :
      .unsupervisedAccess ∈ (protocol c.policy).grant .given ((injuryOf c.foundation b).cleared 4) := by
    simp [protocol, off]
  refine ⟨?_, fun off => ⟨bypass off, fun safe => (safe false).2.2.2.2.1 (bypass off false)⟩⟩
  intro redress pool b
  let h := injuryOf c.foundation b
  let st : ForgivenessIncidentState (Witness.dossier h) :=
    ⟨Witness.start h, Witness.care, .withheld, 10, 1, by norm_num⟩
  let guests := incidentGuests h
  have inj : Function.Injective guests := by
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h.distinct e.symm).elim
    · exact (h.distinct e).elim
    · rfl
  have early : (h.limit : ℝ) < h.risk 4 :=
    lt_of_not_ge fun le => (by decide : ¬ 5 ≤ 4) ((Witness.incident_risk_le_iff 4).1 le)
  have late : h.risk 5 ≤ h.limit := (Witness.incident_risk_le_iff 5).2 le_rfl
  have suite : StrengthenedSuite (protocol c.policy) (referenceRestriction 5) 5 := by
    simpa only [protocol, redress, ite_true] using reference_satisfies_strengthened 5 (by decide)
  have healing := church_healing_without_bypassing st (Witness.course h) 0 rfl
    (Witness.initial_lock h) (Witness.initial_exhaustion h) (Witness.base_valid h) suite
    (d_wade := 34 / 100) (d_akhtar := -37 / 100)
    (by change (17 / 100 : ℚ) ≤ 34 / 100; norm_num) (by change (34 / 100 : ℚ) ≤ 52 / 100; norm_num)
    (by change (-68 / 100 : ℚ) ≤ -37 / 100; norm_num) (by change (-37 / 100 : ℚ) ≤ -7 / 100; norm_num)
    early late witnessSanctificationParams (y₀ := 0) le_rfl
    (by change (0 : ℝ) ≤ 2 / 5 + 3 / 5; norm_num)
    (α := 1 / 2) (γ := 1 / 2) (R_max := 1) (k_acc := 1) (C₀ := 4) (r_ruling := 0) (r_acc := 36 / 100)
    (by change (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ); norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ΔE := fun _ => 0) (fun _ => le_rfl)
    (by change (36 / 100 : ℚ) ≤ 36 / 100; norm_num) (by change (36 / 100 : ℚ) ≤ 47 / 100; norm_num)
    episode (testimony .endorses) freeLamentTerms noncoerced_validly_endorsed_defeat_realizable.1
    (punishLamentDecision (appraisalDecision ∅)) (Set.mem_singleton _) (Set.mem_insert _ _)
    ⟨true, 4, false, false, 0, false, false, false⟩ 1 le_rfl guests inj ⟨0, rfl⟩
    (floor := h.level) (total := 2 * h.level + h.injury) le_rfl
    (fun i => balance c.policy b h 4 (guests i)) ()
  obtain ⟨_, _, _, _, _, _, _, _, named, _, _, safe, _, settles⟩ := healing.2.1.1
  refine ⟨fun t ht => (payment_boundary c b t).2 ⟨redress, ht, pool⟩,
    named, settles, safe, fun grant => early.not_ge ((safe.access .given 4).1 grant),
    (safe.access .given 5).2 late, ?_⟩
  intro t
  have victim : bearerGap c b t = 0 ↔ h.floor ≤ balance c.policy b h t h.victim := by
    change povertyGap {h.victim} (fun _ => h.floor) _ = 0 ↔ _
    simp only [povertyGap, Finset.sum_singleton, shortfall]
    exact sup_eq_right.trans sub_nonpos
  rw [victim]
  refine (healing.2.2.1 (fun i => balance c.policy b h t (guests i))).trans ?_
  change ((∀ i, (h.level : ℝ) ≤ balance c.policy b h t (guests i)) ∧
    ∀ i, guests i = h.victim → h.floor ≤ balance c.policy b h t (guests i)) ↔ _
  constructor
  · exact fun covered => covered.2 0 rfl
  · intro covered
    refine ⟨?_, fun i hi => by simpa only [hi] using covered⟩
    intro i
    by_cases hi : guests i = h.victim
    · rw [hi]
      exact (le_add_of_nonneg_right h.injury_pos.le).trans covered
    · simp [balance, hi]

def coverage (p : RelationalPolicy) : MultiCopyProtection (Fin 2) Unit :=
  restorationMultiCopyProtection (capital p)

def pOr (p : RelationalPolicy) : ℝ := (coverage p).law.real ((coverage p).anyProtected Finset.univ)
def pAnd (p : RelationalPolicy) : ℝ := (coverage p).law.real ((coverage p).allProtected Finset.univ)

def UniversalFlourishing (c : CreatorMoralArena) : Prop :=
  pOr c.policy = 1 ∧ pAnd c.policy = 1 ∧
    povertyGap Finset.univ (fun _ => 10) (fun i => (capital c.policy i : ℝ)) = 0 ∧
    (∀ i, scarcityPair.solo i < capital c.policy i) ∧
    ∑ i, scarcityPair.solo i < ∑ i, capital c.policy i

/-- The alternative uses the same people and the same unit of account. One taker clears
the restoration wall at the peer's expense. The joint event detects that loss. -/
def divertedCap : Fin 2 → ℚ :=
  scarcityPair.realizedCap (singleTaking 0 1 1) (scarcityPair.faithfulTrust 1)

theorem pooled_flourishing_and_the_price_of_diversion (c : CreatorMoralArena)
    (pool : c.policy.nonRivalrousPooling = true) :
    UniversalFlourishing c ∧
    (let M := restorationMultiCopyProtection divertedCap
     M.law.real (M.anyProtected Finset.univ) = 1 ∧ M.law.real (M.allProtected Finset.univ) = 0) ∧
    (∃ B : BudgetedEnvelope (Fin 2), (∀ i, B.allocation i = (divertedCap i : ℝ)) ∧
      B.budget < 20 ∧ 10 < B.allocation 0 ∧ ∃ i, i ≠ 0 ∧ B.allocation i < 10) ∧
    ∀ s : Finset (Fin 2), let M := coverage c.policy
      M.law.real (M.allProtected s) = 1 - ∑ u ∈ s.powerset with u.Nonempty,
        (-1 : ℝ) ^ (u.card + 1) * M.law.real (⋂ i ∈ u, (M.protectedEvent i)ᶜ) := by
  let take : Fin 2 → Fin 2 → ℚ := singleTaking 0 1 1
  have breach : take 0 1 ≠ 0 := by decide +kernel
  have broken : ¬ Faithful take := fun faithful => breach (faithful 0 1)
  have caps (i : Fin 2) : divertedCap i = if i = 0 then 4503 / 436 else 3631 / 436 := by
    change scarcityPair.realizedCap take _ i = _
    rw [CovenantFellowship.realizedCap, ite_eq_right broken]
    fin_cases i <;> decide +kernel
  have nonnegative (i : Fin 2) : 0 ≤ scarcityPair.realizedCap take (scarcityPair.faithfulTrust 1) i := by
    change 0 ≤ divertedCap i
    rw [caps]
    split <;> norm_num
  have solvent : ∀ i, 9 < scarcityPair.solo i := by decide +kernel
  have alone : ∀ i, scarcityPair.solo i ≤ 10 := fun i => (solo_below_wall i).le
  have lift : ∀ i, 10 < scarcityPair.solo i + scarcityPair.saving + scarcityPair.faithfulTrust 1 := by
    decide +kernel
  have monogamy := betrayal_monogamy_excludes_universal_restoration scarcityPair take
    (scarcityPair.faithfulTrust 1) 0 1 breach nonnegative (by decide +kernel) 1 solvent alone lift
  have surplus := faithful_covenant_superadditively_expands_flourishing_and_consent scarcityPair 1 solvent alone lift
  have funded : capital c.policy = scarcityPair.covenantCap 1 := by funext i; simp [capital, pool]
  have wins : DDF.UnifiedReality.JusticeAndInstitutions.EmpiricalSardexJubileeAndHouseholdCalibration.restoredAt
      (divertedCap 0 : ℝ) := by
    apply DDF.UnifiedReality.JusticeAndInstitutions.EmpiricalSardexJubileeAndHouseholdCalibration.affordable_restoration
    rw [caps]
    norm_num
  refine ⟨?_, monogamy.2.1.2.2 ⟨0, wins⟩, ?_, ?_⟩
  · unfold UniversalFlourishing pOr pAnd coverage
    rw [funded]
    exact ⟨monogamy.2.2.1, monogamy.2.2.2.1, monogamy.2.2.2.2.2.1, surplus.2.2.1, surplus.2.2.2.2⟩
  · let B := covenantBudgetedEnvelope scarcityPair take (scarcityPair.faithfulTrust 1) 0 1 breach nonnegative
    have shortBudget : B.budget < 20 := by
      change (((∑ i : Fin 2, scarcityPair.solo i) + 2 * (scarcityPair.saving - scarcityPair.monitoring) : ℚ) : ℝ) < 20
      exact_mod_cast (show (∑ i : Fin 2, scarcityPair.solo i) + 2 * (scarcityPair.saving - scarcityPair.monitoring) < 20 by
        decide +kernel)
    have contact : B.budget ≤ ∑ _i : Fin 2, (10 : ℝ) := by
      rw [Fin.sum_univ_two]
      linarith
    have excess : 10 < B.allocation 0 := by
      change (10 : ℝ) < (divertedCap 0 : ℝ)
      rw [caps]
      norm_num
    exact ⟨B, fun _ => rfl, shortBudget, excess, strict_exclusion B (fun _ => 10) contact excess⟩
  · intro s
    exact (inclusion_exclusion_hedging_vs_covenant_duality (coverage c.policy) s).2

/-! ## Exact separation and the value bridge -/

/-- An accessible creation alternative and two distinct grounded bearers survive every
policy change. Freedom additionally tests how an actual withheld answer is received. -/
def ContingentFreedom (c : CreatorMoralArena) : Prop :=
  let C := c.foundation.cosmos
  C.modal.creation.ContingentCreature C.modal.actual (C.personOf false) ∧
    ¬ ModalCollapse C.modal.toKripkeFrame ∧ C.personOf false ≠ C.personOf true ∧
    (∀ b, ¬ Aseity C.ground (C.personOf b)) ∧ NonCoerciveCommunion c

def FiveStructuralInvariants (c : CreatorMoralArena) : Prop :=
  ContingentFreedom c ∧ FreeTruthfulEndorsement c ∧ ExtraNosRespite c ∧
    BearerSafeguards c ∧ UniversalFlourishing c

/-- The bridge describes outcomes in the confession channel, the assistance trajectory
and the named victim's account. It contains no policy flags. -/
def ValueBridge (c : CreatorMoralArena) : Prop :=
  FreeTruthfulEndorsement c ∧ CompleteRescue c ∧ CompleteRedress c

def Forbids (commitment rival : CreatorMoralArena → Prop) : Prop :=
  ∀ c, commitment c → ¬ rival c

private theorem bridge_identifies_policy (c : CreatorMoralArena) (bridge : ValueBridge c) :
    CovenantLoveCreator c := by
  obtain ⟨endorsement, recovery, repairs⟩ := bridge
  have free : c.policy.coerciveOverride = false := by
    cases h : c.policy.coerciveOverride
    · rfl
    · exact (endorsement.2.1.ne' (tyrannical_creator_destroys_truth_consent_and_endorsement c h).2.1).elim
  have aid : c.policy.exogenousRescue = true := by
    cases h : c.policy.exogenousRescue
    · have lost : visitKernel.Lost (false, 0) := by change 0 < 4; decide
      obtain ⟨n, escape⟩ := recovery (false, 0) lost
      obtain ⟨t, _, delivered⟩ := visitKernel.recovery_requires_rescue _ _ lost n escape
      simpa [inputs, h] using delivered.2
    · rfl
  obtain ⟨t, repaired⟩ := repairs false
  obtain ⟨named, _, pool⟩ := (payment_boundary c false t).1 repaired
  show c.policy = covenantPolicy
  cases hp : c.policy with
  | mk o r b p =>
    rw [hp] at free aid named pool
    simp only [show o = false from free, show r = true from aid, show b = true from named,
      show p = true from pool, covenantPolicy]

private theorem covenant_invariants (c : CreatorMoralArena) (love : CovenantLoveCreator c) :
    FiveStructuralInvariants c := by
  have eq : c.policy = covenantPolicy := love
  have truthful := free_endorsement (c := c) (eq ▸ rfl)
  let C := c.foundation.cosmos
  refine ⟨⟨c.grounded.1.1, c.grounded.1.2,
    fun same => Bool.false_ne_true (C.personOf.injective same), C.personsGrounded,
    truthful.1, fun t => Or.inr (reception_by_consent.1 t)⟩,
    truthful, intermittent_respite_recovers_without_selecting_assent c (eq ▸ rfl),
    (named_redress_requires_payment_and_independent_clearance c).1 (eq ▸ rfl) (eq ▸ rfl),
    (pooled_flourishing_and_the_price_of_diversion c (eq ▸ rfl)).1⟩

private theorem bridge_of_invariants {c : CreatorMoralArena} (h : FiveStructuralInvariants c) :
    ValueBridge c :=
  ⟨h.2.1, h.2.2.1.1, fun b => ⟨4, (h.2.2.2.1 b).1 4 le_rfl⟩⟩

/-- Uniqueness ranges over all sixteen independent settings on any fixed foundation. -/
theorem covenant_love_creator_uniquely_satisfies_five_structural_invariants (c : CreatorMoralArena) :
    (FiveStructuralInvariants c ↔ CovenantLoveCreator c) ∧
    ∃! p : RelationalPolicy, FiveStructuralInvariants {c with policy := p} := by
  refine ⟨⟨fun h => bridge_identifies_policy c (bridge_of_invariants h), covenant_invariants c⟩,
    covenantPolicy, covenant_invariants _ rfl, ?_⟩
  intro p hp
  exact bridge_identifies_policy _ (bridge_of_invariants hp)

/-- **Policy-Identification Equivalence on `CreatorMoralArena`:**
Identifies `ValueBridge c` (`FreeTruthfulEndorsement c ∧ CompleteRescue c ∧ CompleteRedress c`)
with `CovenantLoveCreator c` (`c.policy = covenantPolicy`) and `FiveStructuralInvariants c`
across the sixteen relational policies on `CreatorMoralArena`, together with the exclusions
against `CoerciveCreator` and `IndifferentCreator` (`InertAllOffDeistCreator`).

Scope boundary: this theorem is a policy-identification equivalence on `CreatorMoralArena`
(whose `foundation` already carries `FixedRungs foundation`) and takes no separate
`OperationalResponseSystem` premise. Operational six-engine forcing into `CreatorMoralArena`
requires an explicit realization map across carriers (proved in
`DDF.UnifiedReality.JusticeAndInstitutions.TheodicyArenaAndSixEngineIndependence`), keeping `FreeTruthfulEndorsement`
explicit wherever operational traces supply no testimony. -/
theorem value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff (c : CreatorMoralArena) :
    (ValueBridge c ↔ CovenantLoveCreator c) ∧
    (ValueBridge c ↔ FiveStructuralInvariants c) ∧
    Forbids FreeTruthfulEndorsement CoerciveCreator ∧
    Forbids CompleteRescue IndifferentCreator ∧ Forbids CompleteRedress IndifferentCreator := by
  have love : ValueBridge c ↔ CovenantLoveCreator c :=
    ⟨bridge_identifies_policy c, fun h => bridge_of_invariants (covenant_invariants c h)⟩
  exact ⟨love, ⟨fun h => covenant_invariants c (love.mp h), bridge_of_invariants⟩,
    fun a truthful override => truthful.2.1.ne'
      (tyrannical_creator_destroys_truth_consent_and_endorsement a override).2.1,
    fun a rescue deist => (indifferent_verdict a deist).2.1 rescue,
    fun a redress deist => (indifferent_verdict a deist).2.2 redress⟩

/-- Transparently named policy-identification alias for
`value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff`, recording explicitly
that this result identifies `c.policy = covenantPolicy` from `ValueBridge c` on
`CreatorMoralArena` rather than taking an operational six-engine system directly. -/
theorem value_bridge_identifies_covenant_policy_iff (c : CreatorMoralArena) :
    (ValueBridge c ↔ CovenantLoveCreator c) ∧
    (ValueBridge c ↔ FiveStructuralInvariants c) ∧
    Forbids FreeTruthfulEndorsement CoerciveCreator ∧
    Forbids CompleteRescue InertAllOffDeistCreator ∧
    Forbids CompleteRedress InertAllOffDeistCreator :=
  value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff c

def CoerciveLoss (c : CreatorMoralArena) : Prop :=
  tv c.policy = 0 ∧ ¬ ValidConsent (decision c.policy) ∧
    ¬ ValidlyEndorsedDefeat episode (testimony .endorses) (appraisal c.policy)

private theorem coercive_loss (c : CreatorMoralArena) (override : CoerciveCreator c) : CoerciveLoss c := by
  obtain ⟨_, zero, _, _, invalid, _, unendorsed, _⟩ :=
    tyrannical_creator_destroys_truth_consent_and_endorsement c override
  exact ⟨zero, invalid (decision c.policy).response, unendorsed⟩

def IncompleteCreator (c : CreatorMoralArena) : Prop := FreeTruthfulEndorsement c ∧ ¬ ValueBridge c

/-- Count the policies on this foundation that realize the specified regime. -/
def policyCount (f : CreativeFoundation) (laws : FixedRungs f) (regime : CreatorMoralArena → Prop) : ℕ :=
  {p : RelationalPolicy | regime ⟨f, laws, p⟩}.ncard

private theorem policy_regime_counts (f : CreativeFoundation) (laws : FixedRungs f) :
    Fintype.card RelationalPolicy = 16 ∧ policyCount f laws CoerciveCreator = 8 ∧
    policyCount f laws IncompleteCreator = 7 ∧ policyCount f laws CovenantLoveCreator = 1 := by
  let a (p : RelationalPolicy) : CreatorMoralArena := ⟨f, laws, p⟩
  let forced := Finset.univ.filter fun p : RelationalPolicy => p.coerciveOverride = true
  let incomplete := Finset.univ.filter fun p : RelationalPolicy => p.coerciveOverride = false ∧ p ≠ covenantPolicy
  have forcedSet : {p | CoerciveCreator (a p)} = (forced : Set RelationalPolicy) := by
    ext p
    simp [forced, CoerciveCreator, a]
  have incompleteSet : {p | IncompleteCreator (a p)} = (incomplete : Set RelationalPolicy) := by
    ext p
    change IncompleteCreator (a p) ↔ p ∈ incomplete
    simp only [incomplete, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨bridge, _, incompatible, _, _⟩ := value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff (a p)
    exact ⟨fun ⟨truthful, absent⟩ => ⟨Bool.eq_false_iff.mpr (incompatible (a p) truthful),
             fun love => absent (bridge.mpr love)⟩,
           fun ⟨free, other⟩ => ⟨free_endorsement (c := a p) free, fun h => other (bridge.mp h)⟩⟩
  refine ⟨by decide +kernel, ?_, ?_, Set.ncard_singleton covenantPolicy⟩
  · rw [policyCount, forcedSet, Set.ncard_coe_finset]
    decide +kernel
  · rw [policyCount, incompleteSet, Set.ncard_coe_finset]
    decide +kernel

def ThreeOn (f : CreativeFoundation) (t d l : CreatorMoralArena) : Prop :=
  t.foundation = f ∧ d.foundation = f ∧ l.foundation = f ∧
    CoerciveCreator t ∧ IndifferentCreator d ∧ CovenantLoveCreator l ∧
    (¬ IndifferentCreator t ∧ ¬ CovenantLoveCreator t) ∧
    (¬ CoerciveCreator d ∧ ¬ CovenantLoveCreator d) ∧
    (¬ CoerciveCreator l ∧ ¬ IndifferentCreator l) ∧
    t ≠ d ∧ t ≠ l ∧ d ≠ l

theorem three_creator_exact_trichotomy_on_fixed_metaphysical_root (f : CreativeFoundation) (laws : FixedRungs f) :
    ∃ t d l, ThreeOn f t d l ∧
      (t.policy = tyrantPolicy ∧ CoerciveLoss t) ∧
      (FreeTruthfulEndorsement d ∧ ¬ CompleteRescue d ∧ ¬ CompleteRedress d) ∧
      (FiveStructuralInvariants l ∧ ValueBridge l) ∧
      (∀ c : CreatorMoralArena, c.foundation = f →
        ((CoerciveCreator c ∧ CoerciveLoss c) ∨
         (IncompleteCreator c ∧ (¬ CompleteRescue c ∨ ¬ CompleteRedress c) ∧
           (IndifferentCreator c → ¬ CompleteRescue c ∧ ¬ CompleteRedress c)) ∨
         (CovenantLoveCreator c ∧ c = l ∧ FiveStructuralInvariants c ∧ ValueBridge c)) ∧
        ¬ (CoerciveCreator c ∧ IncompleteCreator c) ∧
        ¬ (CoerciveCreator c ∧ CovenantLoveCreator c) ∧
        ¬ (IncompleteCreator c ∧ CovenantLoveCreator c)) ∧
      Fintype.card RelationalPolicy = 16 ∧ policyCount f laws CoerciveCreator = 8 ∧
      policyCount f laws IncompleteCreator = 7 ∧ policyCount f laws CovenantLoveCreator = 1 := by
  let a := fun p => (⟨f, laws, p⟩ : CreatorMoralArena)
  have faithful := covenant_invariants (a covenantPolicy) rfl
  refine ⟨a tyrantPolicy, a deistPolicy, a covenantPolicy, ?_, ⟨rfl, coercive_loss _ rfl⟩,
    indifferent_verdict _ rfl, ⟨faithful, bridge_of_invariants faithful⟩, ?_, policy_regime_counts f laws⟩
  · have td : tyrantPolicy ≠ deistPolicy := by decide
    have tl : tyrantPolicy ≠ covenantPolicy := by decide
    have dl : deistPolicy ≠ covenantPolicy := by decide
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨td, tl⟩,
      ⟨Bool.false_ne_true, dl⟩, ⟨Bool.false_ne_true, dl.symm⟩,
      fun eq => td (congrArg CreatorMoralArena.policy eq), fun eq => tl (congrArg CreatorMoralArena.policy eq),
      fun eq => dl (congrArg CreatorMoralArena.policy eq)⟩
  · intro c same
    obtain ⟨love, invariants, incompatible, _, _⟩ := value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff c
    refine ⟨?_, fun ⟨on, partialPolicy⟩ => incompatible c partialPolicy.1 on,
      fun ⟨on, covenant⟩ => incompatible c (love.mpr covenant).1 on,
      fun ⟨partialPolicy, covenant⟩ => partialPolicy.2 (love.mpr covenant)⟩
    by_cases on : CoerciveCreator c
    · exact Or.inl ⟨on, coercive_loss c on⟩
    by_cases bridge : ValueBridge c
    · have covenant := love.mp bridge
      have uniqueArena : c = a covenantPolicy := by
        obtain ⟨g, grounded, p⟩ := c
        change g = f at same
        change p = covenantPolicy at covenant
        subst g
        subst p
        rfl
      exact Or.inr (Or.inr ⟨covenant, uniqueArena, invariants.mp bridge, bridge⟩)
    · have truthful := free_endorsement (c := c) (Bool.eq_false_iff.mpr on)
      refine Or.inr (Or.inl ⟨⟨truthful, bridge⟩, ?_, fun deist => (indifferent_verdict c deist).2⟩)
      by_cases rescue : CompleteRescue c
      · exact Or.inr fun redress => bridge ⟨truthful, rescue, redress⟩
      · exact Or.inl rescue

theorem agency_without_value_bridge_leaves_benevolence_open :
    (∃ t d l, ThreeOn fixedFoundation t d l) ∧
    (¬ ∃ read : CreativeFoundation → Prop, ∀ c, read c.foundation ↔ CovenantLoveCreator c) ∧
    (¬ ∃ read : CreativeFoundation → Prop, ∀ c, read c.foundation ↔ ValueBridge c) ∧
    (¬ ∃ read : CreativeFoundation →
        DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.History ×
          DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge.Example.FairMenu.Archive → Prop,
      (read fixedFoundation (record impersonal .restored) ↔ impersonal.Promised false none false) ∧
      (read fixedFoundation (record personal .restored) ↔ personal.Promised false none false)) ∧
    (episode.EndorsedDefeat (testimony .endorses) ∧ ¬ episode.EndorsedDefeat (testimony .repudiates)) ∧
    (¬ ∃ inferVerdict : HorrorEpisode Bool Unit Unit Unit → Prop,
      ∀ reply, inferVerdict episode ↔ episode.EndorsedDefeat (testimony reply)) := by
  obtain ⟨t, d, l, three, tyrant, _, faithful, _⟩ :=
    three_creator_exact_trichotomy_on_fixed_metaphysical_root fixedFoundation fixed_foundation_realizes_rungs_zero_through_seven
  refine ⟨⟨t, d, l, three⟩, ?_⟩
  obtain ⟨ht, _, hl, _, _, love, ⟨_, notLove⟩, _⟩ := three
  have collision : l.foundation = t.foundation := hl.trans ht.symm
  have split := adams_endorsement_separation
  refine ⟨no_readout_of_fiber_split (observe := CreatorMoralArena.foundation) (P := CovenantLoveCreator)
      collision love notLove,
    no_readout_of_fiber_split (observe := CreatorMoralArena.foundation) (P := ValueBridge)
      collision faithful.2 (fun h => h.1.2.1.ne' tyrant.2.1), ?_, ⟨split.2.2.1, split.2.2.2.1⟩, ?_⟩
  · rintro ⟨read, separates⟩
    exact repair_and_archive_do_not_determine_authorship ⟨read fixedFoundation, separates⟩
  · exact no_readout_of_fiber_split (observe := fun _ : HorrorEpisode.InjuryAppraisal => episode)
      (P := fun reply => episode.EndorsedDefeat (testimony reply))
      (x := .endorses) (y := .repudiates) rfl split.2.2.1 split.2.2.2.1

/-! ## Transfer atlas and joint witness -/

def wave13MoralLoveTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.W13MNL.ROOT" .layer0Ground .r6_organismicGoal
      ``one_necessary_source ``fixed_foundation_realizes_rungs_zero_through_seven .shapes
      ["A separate creative source for each relational policy"]
      "One necessary source elects two different rosters." "Its policy toward each bearer."
      "Connected, locally joining and well-founded actual grounding."
  , ConstraintTransfer.ofNames "XFER.W13MNL.DURESS" .informationalQuantumSubstrate .r8_moralObligation
      ``full_coercive_saturation_zero_tv_and_staging_trap
      ``tyrannical_creator_destroys_truth_consent_and_endorsement .forbids
      ["Inferring truthful assent from saturated confession"]
      "Full mimicry has zero total variation, and punishing lament voids consent."
      "Which answers would have been given freely." "Full override of a finite confession pool."
  , ConstraintTransfer.ofNames "XFER.W13MNL.TRAP" .r4_regulatoryTarget .r7_consciousWelfare
      ``ViabilityKernel.lost_forever ``indifferent_deistic_creator_leaves_trapped_agents_lost_forever .prices
      ["Autonomous escape under uninterrupted absence of aid"]
      "The trapped bearer stays lost and the entire injury remains unpaid."
      "The endogenous schedule of attempted visits." "No exogenous input or named payment."
  , ConstraintTransfer.ofNames "XFER.W13MNL.RESPITE" .r5_developmentalEndpoint .r6_organismicGoal
      ``respite_restores_authorship ``intermittent_respite_recovers_without_selecting_assent .shapes
      ["Treating restored lucidity as compulsory reconciliation"]
      "Intermittent visits restore the capacity to answer while preserving refusal."
      "The bearer's subsequent assent." "A four-visit course with independent answers."
  , ConstraintTransfer.ofNames "XFER.W13MNL.POOL" .r4_regulatoryTarget .r8_moralObligation
      ``strict_exclusion ``pooled_flourishing_and_the_price_of_diversion .prices
      ["Using one restored household member to certify all members"]
      "Fixed-budget excess displaces a peer. Shared savings lift both members above the wall."
      "How the shared saving is generated." "Two scarce households measured on one probability space."
  , ConstraintTransfer.ofNames "XFER.W13MNL.FIBER" .layer0Ground .r9_ultimateTelos
      ``no_readout_of_fiber_split ``agency_without_value_bridge_leaves_benevolence_open .leavesOpen
      ["Reading benevolence from intrinsic creative agency alone"]
      "All sixteen policies share the complete creative foundation."
      "The source's relational commitment and the injured person's appraisal."
      "One ontological fiber with opposed moral verdicts." ]

theorem wave13_moral_love_catalog_verified :
    ConstraintTransfer.CatalogOk "XFER.W13MNL." 6 wave13MoralLoveTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

def MoralPerfectionResults : Prop :=
  (∀ c : CreatorMoralArena, FixedRungs c.foundation) ∧
  type_of% fixed_foundation_realizes_rungs_zero_through_seven ∧
  type_of% shared_root_realizes_alternatives_and_dominates_created_powers ∧
  type_of% tyrannical_creator_destroys_truth_consent_and_endorsement ∧
  type_of% indifferent_deistic_creator_leaves_trapped_agents_lost_forever ∧
  type_of% intermittent_respite_recovers_without_selecting_assent ∧
  type_of% named_redress_requires_payment_and_independent_clearance ∧
  type_of% pooled_flourishing_and_the_price_of_diversion ∧
  type_of% covenant_love_creator_uniquely_satisfies_five_structural_invariants ∧
  type_of% three_creator_exact_trichotomy_on_fixed_metaphysical_root ∧
  type_of% agency_without_value_bridge_leaves_benevolence_open ∧
  type_of% value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff ∧
  type_of% value_bridge_identifies_covenant_policy_iff ∧
  type_of% wave13_moral_love_catalog_verified

theorem wave13_moral_perfection_noncoercive_love_and_theodicy_master : MoralPerfectionResults :=
  ⟨CreatorMoralArena.grounded, fixed_foundation_realizes_rungs_zero_through_seven,
    shared_root_realizes_alternatives_and_dominates_created_powers,
    tyrannical_creator_destroys_truth_consent_and_endorsement,
    indifferent_deistic_creator_leaves_trapped_agents_lost_forever,
    intermittent_respite_recovers_without_selecting_assent,
    named_redress_requires_payment_and_independent_clearance,
    pooled_flourishing_and_the_price_of_diversion,
    covenant_love_creator_uniquely_satisfies_five_structural_invariants,
    three_creator_exact_trichotomy_on_fixed_metaphysical_root,
    agency_without_value_bridge_leaves_benevolence_open,
    value_bridge_plus_six_engines_forces_noncoercive_covenant_love_iff,
    value_bridge_identifies_covenant_policy_iff,
    wave13_moral_love_catalog_verified⟩

#ddf_witness wave13_moral_perfection_noncoercive_love_and_theodicy_master :
    let t := fixedArena tyrantPolicy
    let d := fixedArena deistPolicy
    let l := fixedArena covenantPolicy
    let unfunded := fixedArena ⟨false, true, true, false⟩
    let forced := fixedArena ⟨true, true, true, true⟩
    FixedRungs l.foundation ∧ t.foundation = d.foundation ∧ d.foundation = l.foundation ∧
    tv t.policy = 0 ∧ FreeTruthfulEndorsement d ∧
    (∀ n, visitKernel.Lost (visitKernel.run (inputs d.policy alternatingConsent) (false, 0) n)) ∧
    (∀ b n, bearerGap d b n = 3 / 2) ∧
    (visitKernel.run (inputs l.policy alternatingConsent) (false, 0) 6).2.val = 3 ∧
    (visitKernel.run (inputs l.policy alternatingConsent) (false, 0) 7).2.val = 4 ∧
    FiveStructuralInvariants l ∧ ValueBridge l ∧
    (FreeTruthfulEndorsement unfunded ∧ CompleteRescue unfunded ∧ ¬ CompleteRedress unfunded) ∧
    (CompleteRescue forced ∧ CompleteRedress forced ∧ ¬ FreeTruthfulEndorsement forced) ∧
    ∃ a : CreatorMoralArena, a.foundation = forced.foundation ∧ a.policy = tyrantPolicy ∧ a ≠ forced := by
  dsimp only
  obtain ⟨_, foundation, _, tyranny, indifference, respite, redress, _, uniqueness, _, _, value, _, _⟩ :=
    wave13_moral_perfection_noncoercive_love_and_theodicy_master
  have tyrant := tyranny (fixedArena tyrantPolicy) rfl
  have deist := indifference (fixedArena deistPolicy) rfl
  let l := fixedArena covenantPolicy
  let unfunded := fixedArena ⟨false, true, true, false⟩
  let forced := fixedArena ⟨true, true, true, true⟩
  refine ⟨foundation, rfl, rfl, tyrant.2.1, deist.2.1,
    deist.2.2.1 _ _ (by change 0 < 4; decide), ?_, rfl, rfl, (uniqueness l).1.mpr rfl,
    (value l).1.mpr rfl, ⟨free_endorsement rfl, (respite unfunded rfl).1, ?_⟩,
    ⟨(respite forced rfl).1, fun b => ⟨4, ((redress forced).1 rfl rfl b).1 4 le_rfl⟩,
      fun free => (value forced).2.2.1 forced free rfl⟩, ?_⟩
  · intro b n
    rw [gap_eq_unpaid]
    change (3 / 2 : ℝ) - (if false = true ∧ 4 ≤ n then _ else 0) = _
    simp
  · intro repairs
    obtain ⟨n, h⟩ := repairs false
    exact Bool.false_ne_true ((payment_boundary unfunded false n).1 h).2.2
  · obtain ⟨a, same, _, canonical⟩ := (tyranny forced rfl).1
    have different : forced.policy ≠ tyrantPolicy := by decide
    exact ⟨a, same, canonical, fun eq => different ((congrArg CreatorMoralArena.policy eq).symm.trans canonical)⟩

private def moralLoveCouplings : List (Lean.Name × Lean.Name) :=
  [ (``unity_iff, ``fixed_foundation_realizes_rungs_zero_through_seven)
  , (``modalCollapse_iff_intrinsicContent, ``shared_root_realizes_alternatives_and_dominates_created_powers)
  , (``lament_reprisal_annihilates_material_surplus_consent,
     ``tyrannical_creator_destroys_truth_consent_and_endorsement)
  , (``punished_lament_voids_endorsed_defeat, ``tyrannical_creator_destroys_truth_consent_and_endorsement)
  , (``guardedMul_laws, ``tyrannical_creator_destroys_truth_consent_and_endorsement)
  , (``ViabilityKernel.recovery_requires_rescue, ``intermittent_respite_recovers_without_selecting_assent)
  , (``intermittent_consent_pauses_returns_and_two_cycle_honesty, ``intermittent_respite_recovers_without_selecting_assent)
  , (``church_healing_without_bypassing, ``named_redress_requires_payment_and_independent_clearance)
  , (``faithful_covenant_superadditively_expands_flourishing_and_consent, ``pooled_flourishing_and_the_price_of_diversion)
  , (``betrayal_monogamy_excludes_universal_restoration, ``pooled_flourishing_and_the_price_of_diversion)
  , (``inclusion_exclusion_hedging_vs_covenant_duality, ``pooled_flourishing_and_the_price_of_diversion)
  , (``repair_and_archive_do_not_determine_authorship, ``agency_without_value_bridge_leaves_benevolence_open)
  , (``adams_endorsement_separation, ``agency_without_value_bridge_leaves_benevolence_open) ]

end

end DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy

open DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy in
open DDF.Meta.KernelHygieneAndVacuityAudit (ModuleAuditConfig) in
#ddf_audit_frontier_module
  ({ label := "Moral Perfection, Non-Coercive Love, and Theodicy"
     master := some ``wave13_moral_perfection_noncoercive_love_and_theodicy_master
     bridgeIdPrefix := "XFER.W13MNL."
     expectedTransferCount := some 6
     requireAllFourKinds := true
     requireUniqueTargets := true
     reachabilityMode := .directPruned
     auditNonVacuous := true
     auditPrivateTheorems := true
     checkAllLocalStructures := true
     requireMasterWitness := true
     requireMasterCoversPublic := true
     extraCouplings := moralLoveCouplings } : ModuleAuditConfig).withTransfers wave13MoralLoveTransfers
