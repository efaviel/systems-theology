import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Reality.TimeCausationAndPersistence
import DDF.Reality.JusticeRedressAndFinality
import DDF.Reality.MindModelAndArtificialAgency
import DDF.Hinges.FreeRefusalVsRestorativeGraceHinge
import DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress

/-!
# Personal Identity, Redress, and Final Destiny

- **Purpose:** Formal models of duplication impossibility (`OnlyXAndY`), same-bearer resurrection routes, bearer-indexed redress, gift-grounded standing vs. entrusted office, and final-destiny trilemma outcomes.
- **Claims and Loci Covered:** Chapters 38 to 41 (`c38-identity`, `c39-redress`, `c40-verdict`, `c41-renewal`); Appendix B Claims `8`, `15`, `39`, `40`, `63`.
- **Formal Boundaries:** Case histories establish consistency and non-entailment; numerical identity across a gap remains a metaphysical commitment, and universal restoration depends on Hinge 4 (`FiniteResistanceUnderLastingClarity` vs. `PermanentSelfSealing` and `EndlessDeliberation`).
- **Connected Hinges and Frontier Modules:** `DDF.Hinges.FreeRefusalVsRestorativeGraceHinge` (`both_exact_hinges`, `oscillating_countermodel`, `HonorsOnlyVoluntarySeals`, `cessation_iff_voluntary_seal`, `endless_deliberation_null`, `hardening_breaks_binding_iff_seal`) and `DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress` (`swapped_delivery_separation`).
-/

namespace DDF.IdentityAndFinality

open DDF.Reality
open DDF.Reality.TimeCausationAndPersistence

/-! ### Part 1: Two-Copy Duplication Impossibility & Intrinsicness (Ch. 13, 38) -/

/--
  Two-Copy Duplication Impossibility Theorem (Ch. 13 `c13-persistence`, Ch. 38 `c38-identity`):
  If a qualitative or causal copy relation `CopyOf` permits two distinct
  successors (`y1 != y2`) to stand in `CopyOf` to the same predecessor `x`,
  then `CopyOf` cannot be sufficient for numerical identity (`=`).
-/
theorem branching_copy_cannot_constitute_identity
    {Entity : Type} (CopyOf : Entity → Entity → Prop)
    (hBranch : ∃ x y1 y2, y1 ≠ y2 ∧ CopyOf y1 x ∧ CopyOf y2 x) :
    ¬ (∀ y x, CopyOf y x → y = x) := by
  intro hId
  rcases hBranch with ⟨x, y1, y2, hNeq, h1, h2⟩
  exact separated_successors_cannot_both_persist (Setoid.ker (@id Entity)) (p := x) hNeq
    ⟨(hId y1 x h1).symm, (hId y2 x h2).symm⟩

/--
  Single-Copy Fallacy / Only-x-and-y Theorem (Ch. 38 `c38-identity`):
  "Producing only one copy does not solve that problem, since absence of a
  competitor cannot turn resemblance into identity."
  Formalized via two scenarios (`SingleCopy` vs. `TwoCopies`) in which
  successor `s1` has the exact same intrinsic causal/qualitative link to `orig`,
  proving that any "unique-copy" identity criterion violates the intrinsicness
  principle (`OnlyXAndY`).
-/
inductive CopyScenario where
  | singleCopy
  | twoCopies
  deriving DecidableEq, Repr

inductive CopyEntity where
  | orig
  | copy1
  | copy2
  deriving DecidableEq, Repr

def copyLink : CopyScenario → CopyEntity → CopyEntity → Prop
  | .singleCopy, .copy1, .orig => True
  | .twoCopies, .copy1, .orig => True
  | .twoCopies, .copy2, .orig => True
  | _, _, _ => False

/-- A "closest continuer / no-competitor" rule declares `y` identical to `x`
    iff `y` is the unique copy of `x` in that scenario. -/
def UniqueCopyIdentifies (sc : CopyScenario) (y x : CopyEntity) : Prop :=
  copyLink sc y x ∧ ∀ z, copyLink sc z x → z = y

theorem unique_copy_violates_intrinsicness :
    (copyLink .singleCopy .copy1 .orig ↔ copyLink .twoCopies .copy1 .orig) ∧
    UniqueCopyIdentifies .singleCopy .copy1 .orig ∧
    ¬ UniqueCopyIdentifies .twoCopies .copy1 .orig := by
  refine ⟨?_, ?_, ?_⟩
  · simp [copyLink]
  · refine ⟨trivial, ?_⟩
    intro z hz
    cases z <;> simp [copyLink] at hz ⊢
  · intro ⟨_, hUniq⟩
    have hEq := hUniq .copy2 trivial
    cases hEq

/-- The original and candidate are fixed. Their recorded link can stay the
    same even when the number of eligible successors changes. -/
theorem unique_copy_rule_is_not_intrinsic :
    ¬ IntrinsicVerdict (fun w y => (y, copyLink w y .orig))
      (fun w y => UniqueCopyIdentifies w y .orig) := by
  let eligible := fun w y => copyLink w y .orig
  have shared (w y) : UniqueCopyIdentifies w y .orig ↔ SoleCandidate eligible w y := by
    constructor
    · rintro ⟨hy, unique⟩
      exact ⟨⟨hy, trivial⟩, fun _ ha _ hb => (unique _ ha.1).trans (unique _ hb.1).symm⟩
    · rintro ⟨hy, single⟩
      exact ⟨hy.1, fun z hz => single (show z ∈ _ from ⟨hz, trivial⟩) hy⟩
  have fails := rival_defeats_intrinsic_uniqueness (fun w y => (y, copyLink w y .orig))
    eligible ((shared _ _).mp unique_copy_violates_intrinsicness.2.1)
    (v := .twoCopies) rfl (by trivial) (y := .copy2) (by trivial) (by decide)
  intro intrinsic
  exact fails.2 fun w v x y eq => (shared w x).symm.trans ((intrinsic w v x y eq).trans (shared v y))

/-! ### Part 2: Non-Transferable Bearer (`N`), Dispositions (`Theta_t`), and Three Routes (Ch. 38-40) -/

/-- The three intermediate-state continuity routes kept open in Ch. 38 (`c38-continuance-model`). -/
inductive ContinuityRoute where
  | survivingForm
  | continuedEmbodiment
  | genuineGap
  deriving DecidableEq, Repr

/-- A creature's state separates non-transferable individual nature/act of being
    (`bearerId` = `N`), acquired governing dispositions (`disposition` = `Theta_t`),
    recall capacity, and historical entrustment status. -/
structure PersonState where
  bearerId : Nat              -- Non-transferable individual esse / given nature N
  predatoryOrganization : Bool -- Corrupted governing Theta_t
  entrustmentForfeited : Bool  -- Judicial forfeiture of abused historical office/charge
  recallIntact : Bool          -- Present autobiographical recall (not an identity threshold!)
  inCommunion : Bool           -- Received healed participation
  deriving DecidableEq, Repr

/-- The two stocks in the case history name the mother and the daughter. -/
def personNumber (s : RenewalStage) : Nat := if s.stock then 1 else 2

/-- In this dementia trajectory intact recall is lost at the first later visit. -/
def recallAtVisit (s : RenewalStage) : Bool := decide (s.tick = 0)

def HasEqualBasicStanding (addressed : Bearer RenewalStage → Prop) (s : RenewalStage) : Prop :=
  addressed (bearerOf s)

/-- Every basic claim on the bearer survives the directed succession of visits.
    The date and the witnessed lineage supply persistence independently of recall. -/
theorem dementia_preserves_bearer_and_standing (stock : Bool) (n : Nat) :
    let first : RenewalStage := ⟨stock, 0⟩
    let later : RenewalStage := ⟨stock, n + 1⟩
    recallAtVisit first = true ∧ recallAtVisit later = false ∧ SameBearer first later ∧
      ∀ claim, HasEqualBasicStanding claim first ↔ HasEqualBasicStanding claim later := by
  let later : RenewalStage := ⟨stock, n + 1⟩
  have path := RenewalStage.reachable_from_birth later
  have transport := (accountability_on_paths_iff RenewalStage.history.step).2
    (fun {_ _} edge => Relation.EqvGen.rel _ _ edge) path
  exact ⟨rfl, by simp [recallAtVisit], (accountability_iff_sameBearer ..).1 transport, transport⟩

/-- The label of a reconstituted body is fixed by the proposed return map.
    Choosing that map is the additional identity premise in the gap case. -/
def ContinuityRoute.interpret (r : ContinuityRoute) (resume : Nat ≃ Nat) :
    TimeCausationAndPersistence.ContinuityRoute Nat :=
  match r with
  | .survivingForm => .intermediateState Nat (Equiv.refl _) (Equiv.refl _)
  | .continuedEmbodiment => .continuousEmbodiment
  | .genuineGap => .reconstitution 1 resume

/-- All three routes are consistent with the same endpoint bearer under a
    reidentification fixing this individual. -/
theorem all_three_routes_satisfy_same_bearer (id : Nat) (resume : Nat ≃ Nat)
    (reidentified : resume id = id) (r : ContinuityRoute) :
    SameBearer (DisruptionStage.before (route := r.interpret resume) id)
      (DisruptionStage.after id) := by
  apply (DisruptionStage.sameBearer_before_after_iff ..).2
  cases r with
  | survivingForm | continuedEmbodiment => rfl
  | genuineGap => exact reidentified

/-- Agreement of all three routes at this body label is exactly the additional
    commitment that the reconstitution map fixes this individual. -/
theorem three_routes_agree_iff_reidentified (id : Nat) (resume : Nat ≃ Nat) :
    (∀ r : ContinuityRoute, SameBearer (DisruptionStage.before (route := r.interpret resume) id)
      (DisruptionStage.after id)) ↔ resume id = id :=
  ⟨fun every => (DisruptionStage.sameBearer_before_after_iff ..).mp (every .genuineGap),
    fun fixed => all_three_routes_satisfy_same_bearer id resume fixed⟩

/-- Both proposals have an empty interior for the same positive waiting time.
    Straight and exchanged reidentification disagree on the very same body labels. -/
theorem gap_observations_do_not_settle_identity :
    let straight := TimeCausationAndPersistence.ContinuityRoute.reconstitution 1 (Equiv.refl Bool)
    let exchanged := TimeCausationAndPersistence.ContinuityRoute.reconstitution 1 Equiv.boolNot
    SameBearer (DisruptionStage.before (route := straight) false) (.after false) ∧
      ¬ SameBearer (DisruptionStage.before (route := exchanged) false) (.after false) ∧
      SameBearer (DisruptionStage.before (route := exchanged) false) (.after true) ∧
      (∀ s : DisruptionStage straight, ¬ (0 < s.date ∧ s.date < 2)) ∧
      (∀ s : DisruptionStage exchanged, ¬ (0 < s.date ∧ s.date < 2)) := by
  exact ⟨(DisruptionStage.sameBearer_before_after_iff ..).2 rfl,
    fun h => Bool.noConfusion ((DisruptionStage.sameBearer_before_after_iff ..).1 h),
    (DisruptionStage.sameBearer_before_after_iff ..).2 rfl,
    (DisruptionStage.reconstitution_without_intervening_stage 1 (Equiv.refl Bool) false).2.2,
    (DisruptionStage.reconstitution_without_intervening_stage 1 Equiv.boolNot false).2.2⟩

/-! ### Consciousness in the interval (Ch. 38, line 87) -/

/-- An episode is one state token of a human subject at an occasion. A kind
    may realize that token even on a theory that distinguishes the kinds.
    The common domain also permits strict equality of kinds. -/
structure MindBrainModel (Episode Kind : Type) where
  intermediate : Episode → Prop
  instantiates : Episode → Kind → Prop
  conscious : Kind → Prop
  neural : Kind → Prop
  physical : Kind → Prop
  realizes : Kind → Episode → Prop
  neuralIsPhysical : ∀ k, neural k → physical k
  physicalInstanceRealizes : ∀ e k, physical k → instantiates e k → realizes k e

namespace MindBrainModel

variable {Episode Kind : Type} (M : MindBrainModel Episode Kind)

def StrictTypeIdentity : Prop :=
  ∀ k, M.conscious k → ∃ b, M.neural b ∧ k = b

def Occurs (family : Kind → Prop) (e : Episode) : Prop :=
  ∃ k, family k ∧ M.instantiates e k

def PhysicallyRealized (e : Episode) : Prop := ∃ k, M.physical k ∧ M.realizes k e

def NonphysicalConsciousInterval : Prop :=
  ∃ e, M.intermediate e ∧ M.Occurs M.conscious e ∧ ¬ M.PhysicallyRealized e

/-- Type identity supplies a physical instance at the very same occasion. -/
theorem type_identity_requires_realization (identity : M.StrictTypeIdentity) :
    ∀ e, M.Occurs M.conscious e → M.PhysicallyRealized e := by
  intro e ⟨k, conscious, occurs⟩
  obtain ⟨b, neural, rfl⟩ := identity k conscious
  have physical := M.neuralIsPhysical k neural
  exact ⟨k, physical, M.physicalInstanceRealizes e k physical occurs⟩

/-- This weaker realization commitment also suffices if independently
    attributed to biological naturalism. No type equality is needed here. -/
theorem nonphysical_interval_refutes_realization (interval : M.NonphysicalConsciousInterval) :
    ¬ (∀ e, M.Occurs M.conscious e → M.PhysicallyRealized e) := by
  obtain ⟨e, _, conscious, noPhysical⟩ := interval
  exact fun realization => noPhysical (realization e conscious)

theorem nonphysical_conscious_interval_excludes_strict_type_identity
    (interval : M.NonphysicalConsciousInterval) : ¬ M.StrictTypeIdentity :=
  fun identity => M.nonphysical_interval_refutes_realization interval
    (M.type_identity_requires_realization identity)

/-- A conscious interval itself is consistent with type identity. The one kind
    is instantiated both in ordinary life (false) and in the interval (true). -/
theorem physically_realized_interval_is_compatible :
    ∃ M : MindBrainModel Bool Unit, M.StrictTypeIdentity ∧
      ¬ M.intermediate false ∧ M.Occurs M.conscious false ∧
      M.intermediate true ∧ M.Occurs M.conscious true := by
  let M : MindBrainModel Bool Unit := {
    intermediate := (· = true), instantiates := fun _ _ => True,
    conscious := fun _ => True, neural := fun _ => True, physical := fun _ => True,
    realizes := fun _ _ => True, neuralIsPhysical := fun _ h => h,
    physicalInstanceRealizes := fun _ _ _ _ => trivial }
  exact ⟨M, fun k _ => ⟨k, trivial, rfl⟩, Bool.noConfusion, ⟨(), trivial, trivial⟩,
    rfl, ⟨(), trivial, trivial⟩⟩

/-- Ordinary embodied consciousness and a conscious, unrealized interval
    coexist if the two episodes instantiate different conscious kinds. -/
theorem ordinary_realization_does_not_decide_the_interval :
    ∃ M : MindBrainModel Bool Bool,
      M.Occurs M.conscious false ∧ M.PhysicallyRealized false ∧ ¬ M.intermediate false ∧
      M.NonphysicalConsciousInterval := by
  let M : MindBrainModel Bool Bool := {
    intermediate := (· = true), instantiates := (· = ·),
    conscious := fun _ => True, neural := (· = false), physical := (· = false),
    realizes := fun k e => e = k, neuralIsPhysical := fun _ h => h,
    physicalInstanceRealizes := fun _ _ _ occurs => occurs }
  refine ⟨M, ⟨false, trivial, rfl⟩, ⟨false, rfl, rfl⟩, by decide,
    true, rfl, ⟨true, trivial, rfl⟩, ?_⟩
  rintro ⟨k, physical, occurs⟩
  exact Bool.noConfusion (Eq.trans (show true = k from occurs) physical)

/-- For readings on a common taxonomy, equality of the realized conscious
    and neural label entails the shared episode-based identity criterion.
    Nonempty experience and the interpretation of both readings are explicit. -/
theorem strict_identity_on_episode_readings {Report : Type}
    (readings : MindModelAndArtificialAgency.EpisodeModel Episode Kind Kind Report)
    (experience : ∀ e k, readings.experience e = some k ↔ M.conscious k ∧ M.instantiates e k)
    (neural : ∀ e k, readings.neural e = some k ↔ M.neural k ∧ M.instantiates e k)
    (witness : ∃ e k, readings.experience e = some k) (identity : M.StrictTypeIdentity) :
    readings.StrictMindBrainIdentity := by
  apply readings.realized_identity_iff.mpr
  refine ⟨witness, ?_⟩
  intro e k observed
  have conscious := ((experience e k).1 observed).1
  obtain ⟨_, brain, rfl⟩ := identity k conscious
  exact ⟨k, fun t => by simp only [experience, neural, conscious, brain, true_and]⟩

end MindBrainModel

open DDF.Reality.JusticeRedressAndFinality

/-- The subject remains present and excluded through the specified epoch.
    The next epoch records the proposed outcome; `debt` and `gravity` are
    parameterized rather than hardcoded to zero and `False`. -/
def afterJudgment (outcome : PersonalState) (through : Nat := 0)
    (debt : Nat := 0) (gravity : Prop := False) : MoralHistory where
  state t := if t ≤ through then .excluded else outcome
  initiallyExcluded := by simp
  settled t u htu hn := by
    have late : ¬ t ≤ through := fun early => hn (by simp [early])
    simp [late, show ¬ u ≤ through by omega]
  response t := if t = 0 then
    match outcome with
    | .communion => .freelyAcceptsInvitation
    | .excluded => .freelyDeclines
    | .ceased => .unrecorded
    else .unrecorded
  silentAfterCessation t ht := by cases t <;> simp_all
  deadline := none
  windowClosed := by simp
  respectsRefusal d u refusal _ entry := by
    split at entry <;> cases outcome <;> by_cases hd : d = 0 <;> simp_all
  initialDebt := debt
  infiniteGravity := gravity
  acts _ := none

theorem afterJudgment_parameterizes_debt_and_gravity (outcome : PersonalState) (through debt : Nat)
    (gravity : Prop) :
    (afterJudgment outcome through debt gravity).initialDebt = debt ∧
    (afterJudgment outcome through debt gravity).infiniteGravity = gravity :=
  ⟨rfl, rfl⟩

private theorem afterJudgment_lasts (s : PersonalState) (through : Nat := 0) :
    LastingState (afterJudgment s through) s := by
  apply Filter.eventually_atTop.2
  exact ⟨through + 1, fun t ht => by simp [afterJudgment, show ¬ t ≤ through by omega]⟩

/-! ### Effective redress and release of a claim (Chapter 39) -/

inductive DamagedGood where
  | safeAgency | reputation
  deriving DecidableEq

inductive Remedy where
  | meeting | independentSupport
  deriving DecidableEq

inductive LostChoice where
  | declineContact
  deriving DecidableEq

abbrev Injury (Good : Type) := VictimLoss Nat Nat Good LostChoice
abbrev Repair := Redress Nat Nat DamagedGood LostChoice Remedy
abbrev RedressAccount := AccountabilityLedger Nat Nat DamagedGood LostChoice Remedy
abbrev FamilyClaim := RemedyClaim Nat Nat DamagedGood LostChoice Remedy
abbrev FamilySchedule := DeliverySchedule Nat Nat DamagedGood LostChoice Remedy

def daughtersInjury : Injury DamagedGood := ⟨⟨1, 2, 0⟩, .safeAgency, 1, by decide, .declineContact⟩

def repeatedInjury : Injury DamagedGood :=
  { daughtersInjury with wrong := { daughtersInjury.wrong with event := 1 } }

def injuryClaim (w : Injury DamagedGood) (measure : Remedy) : FamilyClaim :=
  ⟨w.wrong.victim, w, measure, 0⟩

/-- Each actual shipment funds a single issuance of independent support. -/
def receivedSupport (w : Injury DamagedGood) : Repair where
  deliveredTo := w.wrong.victim
  good := w.deprivedGood
  quantity := w.required
  credit c := if c = injuryClaim w .independentSupport then w.required else 0
  budget cs := by
    classical
    by_cases mem : injuryClaim w .independentSupport ∈ cs <;> simp [Finset.sum_ite_eq', mem]
  canUse p g := p = w.wrong.victim ∧ g = w.deprivedGood
  available p := {choice | p = w.wrong.victim ∧ choice = w.lostChoice}

def supportSchedule : FamilySchedule where
  verdict := {daughtersInjury.wrong, repeatedInjury.wrong}
  delivered
    | 1 => [receivedSupport daughtersInjury]
    | 2 => [receivedSupport repeatedInjury]
    | _ => []

def familyLives (_ : Nat) : MoralHistory := afterJudgment .communion 1

private theorem family_member_present (p t : Nat) : (familyLives p).state t ≠ .ceased := by
  change (if t ≤ 1 then PersonalState.excluded else .communion) ≠ .ceased
  split <;> decide

/-- Recovery of capacity requires a delivery while this victim is present. -/
abbrev RedressAccount.EffectiveRedress (A : RedressAccount) (lives : Nat → MoralHistory)
    (w : Injury DamagedGood) (t : Nat) := ReceivesRedressAt lives w A.schedule t

private theorem support_effective (w : Injury DamagedGood) (condemned : w.wrong ∈ supportSchedule.verdict) :
    EffectiveRedress supportSchedule.verdict w (receivedSupport w) := by
  intro c
  cases c with
  | addressesDeprivation =>
    exact ⟨rfl, injuryClaim w .independentSupport, rfl, rfl, by simp [receivedSupport]⟩
  | reachesVictim => rfl
  | receivable | restoresAgency => exact ⟨rfl, rfl⟩
  | condemnsWrong => exact condemned

/-- Even if the shipment is large enough and both wrongs have been condemned,
    a unit assigned to one incident cannot satisfy an uncredited incident. -/
theorem received_support_identifies_injury {funded requested : Injury DamagedGood}
    {verdict : Verdict Nat Nat} (effective : EffectiveRedress verdict requested (receivedSupport funded)) :
    requested = funded := by
  obtain ⟨_, c, _, target, amount⟩ := effective .addressesDeprivation
  by_cases assigned : c = injuryClaim funded .independentSupport
  · exact target.symm.trans (congrArg (·.wrong) assigned)
  · have zero : requested.required ≤ 0 := by simpa [receivedSupport, assigned] using amount
    exact (requested.nonzero.not_ge zero).elim

private theorem daughters_support_received :
    ReceivesClaimAt familyLives (injuryClaim daughtersInjury .independentSupport) supportSchedule 1 :=
  ⟨rfl, by decide, _, List.mem_singleton_self _,
    support_effective daughtersInjury (by simp [supportSchedule]),
    by simp [receivedSupport, injuryClaim]⟩

/-- The injuries have identical parties, deprivation, required amount and lost
    choice. Both are condemned. Only the second shipment repairs the second loss. -/
theorem repeated_injury_needs_its_own_credit :
    daughtersInjury.wrong.event ≠ repeatedInjury.wrong.event ∧
    daughtersInjury.wrong.offender = repeatedInjury.wrong.offender ∧
    daughtersInjury.wrong.victim = repeatedInjury.wrong.victim ∧
    daughtersInjury.deprivedGood = repeatedInjury.deprivedGood ∧
    daughtersInjury.required = repeatedInjury.required ∧
    daughtersInjury.lostChoice = repeatedInjury.lostChoice ∧
    repeatedInjury.wrong ∈ supportSchedule.verdict ∧
    ReceivesRedressAt familyLives daughtersInjury supportSchedule 1 ∧
    ¬ ReceivesRedressAt familyLives repeatedInjury supportSchedule 1 ∧
    ReceivesRedressAt familyLives repeatedInjury supportSchedule 2 := by
  have first := support_effective daughtersInjury (by simp [supportSchedule])
  have second := support_effective repeatedInjury (by simp [supportSchedule])
  refine ⟨by decide, rfl, rfl, rfl, rfl, rfl, by simp [supportSchedule],
    ⟨by decide, _, List.mem_singleton_self _, first⟩, ?_,
    ⟨by decide, _, List.mem_singleton_self _, second⟩⟩
  rintro ⟨_, r, sent, paid⟩
  obtain rfl : r = receivedSupport daughtersInjury := List.mem_singleton.mp sent
  have stock := two_losses_require_combined_quantity (by decide : daughtersInjury ≠ repeatedInjury) first paid
  exact (by decide : ¬ (1 + 1 ≤ 1)) stock

/-- Negating each condition separately defeats actual receipt of capacity repair. -/
theorem five_redress_requirements_are_independent (omitted : RedressCondition) :
    ∃ (lives : Bool → MoralHistory) (s : DeliverySchedule Bool Bool Bool Bool Bool) (r : _),
      (lives deniedCare.wrong.victim).state 0 = .excluded ∧ s.delivered 0 = [r] ∧
      r.quantity = 1 ∧ (∀ c ≠ omitted, c.Holds s.verdict deniedCare r) ∧
      ¬ ReceivesRedressAt lives deniedCare s 0 :=
  omitted_condition_prevents_reception omitted

/-- The public correction can be complete while a delivered intervention leaves
    the lost choice unavailable. It is still a genuine vindication of this victim. -/
theorem completed_vindication_with_unrecovered_capacity :
    ∃ (record : PublicCorrection Bool Bool) (s : DeliverySchedule Bool Bool Bool Bool Bool) (r : _),
      Vindicated s.verdict record deniedCare.wrong ∧
      s.delivered 0 = [r] ∧ (∀ c ≠ RedressCondition.restoresAgency, c.Holds s.verdict deniedCare r) ∧
      deniedCare.lostChoice ∉ r.available deniedCare.wrong.victim ∧
      ¬ ReceivesRedressAt familyLivesForCase deniedCare s 0 := by
  obtain ⟨record, s, r, truth, sent, delivered, missing⟩ := vindication_can_precede_recovery_of_agency
  refine ⟨record, s, r, truth, sent, delivered, missing, ?_⟩
  rintro ⟨_, d, hd, effective⟩
  rw [sent, List.mem_singleton] at hd
  exact missing (hd ▸ effective .restoresAgency)
where familyLivesForCase := fun _ : Bool => afterJudgment .communion

/-- All receipts up to an arbitrary date can coexist with failure of every
    promise of unbroken future care, even while the recipient remains alive. -/
theorem finite_care_does_not_establish_continuing_care (last : Nat) :
    ∃ s : FamilySchedule, (∀ t ≤ last, ReceivesRedressAt familyLives daughtersInjury s t) ∧
      ∀ k, ¬ ContinuingCareFrom familyLives daughtersInjury s k := by
  let s : FamilySchedule := {supportSchedule with delivered := fun t =>
    if t ≤ last then [receivedSupport daughtersInjury] else []}
  refine ⟨s, ?_, ?_⟩
  · intro t ht
    exact ⟨family_member_present _ t, _, by simp [s, ht], support_effective _ (by simp [supportSchedule])⟩
  · intro k care
    obtain ⟨_, r, sent, _⟩ := care (max k (last+1)) (le_max_left ..)
    have late : ¬ max k (last+1) ≤ last := by omega
    simp [s, late] at sent

def daughtersRelease : WaiverRequest Nat Nat DamagedGood LostChoice Remedy :=
  ⟨0, 2, injuryClaim daughtersInjury .meeting, injuryClaim daughtersInjury .independentSupport⟩

private def signedRefusal : AssentRecord Nat Nat DamagedGood LostChoice Remedy where
  signer := 2
  incident := daughtersInjury
  scope := {daughtersRelease.claim}
  terms := {
    facts := {daughtersInjury}, material := {daughtersInjury}, disclosed := {daughtersInjury}
    understood := True, assented := True, exits := {daughtersRelease.alternative}
    usable := {daughtersRelease.alternative}, reprisals := ∅ }
  incidentScoped := by rintro _ rfl; rfl

def supportAccount : RedressAccount where
  accounts := {
    history := {x | x.1 = x.2.wrong.victim}
    nextOccurrence := 1
    issued := {c | c.bearer = c.wrong.wrong.victim ∧ c.occurrence = 0}
    discharged := ∅
    recorded := fun _ h => h.1
    beforeNext := fun _ h => by rw [h.2]; decide
    discharged_issued := Set.empty_subset _ }
  schedule := supportSchedule
  signed t := {s | t = 0 ∧ s = signedRefusal}
  waivable _ := {daughtersRelease.claim}
  accessible _ := {daughtersRelease.alternative}

theorem daughters_release_is_valid : ScopedVoluntaryWaiver supportAccount daughtersRelease := by
  have free : signedRefusal.terms.Free :=
    ⟨trivial, trivial, Set.Subset.rfl, fun _ h => h.2, ⟨_, rfl, rfl⟩, Set.disjoint_empty _⟩
  refine ⟨⟨⟨signedRefusal, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, free⟩,
    Set.Subset.rfl, ?_, ?_⟩, rfl, rfl, rfl, by decide, ?_, rfl⟩
  · rintro _ rfl
    rfl
  · exact Set.singleton_subset_iff.mpr ⟨⟨rfl, rfl⟩, Set.notMem_empty _⟩
  · exact ⟨⟨rfl, rfl⟩, Set.notMem_empty _⟩

/-- Waiving a meeting leaves the sibling incident, the alternative remedy and
    the receipt history intact. The alternative is actually delivered on day one. -/
theorem waiver_alone_does_not_repair :
    let released := supportAccount.release daughtersRelease
    daughtersRelease.claim ∉ released.accounts.owed ∧
    daughtersRelease.alternative ∈ released.accounts.owed ∧
    injuryClaim repeatedInjury .meeting ∈ released.accounts.owed ∧
    ¬ RedressAccount.EffectiveRedress released familyLives daughtersInjury 0 ∧
    RedressAccount.EffectiveRedress released familyLives daughtersInjury 1 := by
  have scope := valid_release_scope _ _ daughters_release_is_valid
  have kept := release_preserves_accountability _ _ daughters_release_is_valid
  refine ⟨kept.2.1, kept.2.2.1, ?_, ?_, ?_⟩
  · rw [scope]
    exact ⟨⟨⟨rfl, rfl⟩, Set.notMem_empty _⟩, by decide⟩
  · rw [RedressAccount.EffectiveRedress, release_preserves_reception]
    rintro ⟨_, r, sent, _⟩
    exact List.not_mem_nil sent
  · apply (release_preserves_reception ..).2
    exact receives_iff_credited_claim.2 ⟨_, rfl, daughters_support_received⟩

/-! ### Restorative judgment (Chapters 39 and 40) -/

structure JudgmentScenario where
  before : RenewalStage
  rebuilding : RenewalStage
  afterStage : RenewalStage
  victim : RenewalStage
  stagesOrdered : before.tick < rebuilding.tick ∧ rebuilding.tick < afterStage.tick
  jointAssessment : victim.tick = afterStage.tick
  state : RenewalStage → PersonState
  numbered : ∀ s, (state s).bearerId = personNumber s
  lives : Nat → MoralHistory
  communionRecorded : ∀ s, (state s).inCommunion = true ↔
    (lives (personNumber s)).state s.tick = .communion
  healedDisposition : ∀ s, (state s).inCommunion = true → (state s).predatoryOrganization = false
  injury : Injury DamagedGood
  authorBefore : injury.wrong.offender = personNumber before
  injuredNeighbor : injury.wrong.victim = personNumber victim
  distinctPersons : injury.wrong.offender ≠ injury.wrong.victim
  recordedActs : RenewalStage → Set (Wrongdoing Nat Nat)
  occurrence : injury.wrong ∈ recordedActs before
  claimsAsOwn : RenewalStage → Set (Wrongdoing Nat Nat)
  cites : RenewalStage → Set (RenewalStage × Wrongdoing Nat Nat)
  grieves : RenewalStage → Set (Wrongdoing Nat Nat)
  relations : Nat → RelationalResponse injury.wrong
  contactParticipantsPresent : ∀ t, injury.wrong ∈ (relations t).evidence.actualContact →
    (lives injury.wrong.offender).state t ≠ .ceased ∧ (lives injury.wrong.victim).state t ≠ .ceased
  contactEnforced : Nat → Prop
  redress : RedressAccount

def HistoricalAuthorAt (j : JudgmentScenario) (s : RenewalStage) : Prop :=
  j.injury.wrong ∈ j.recordedActs j.before ∧ AttributableAt j.before s

/-- A living speaker names the incident and cites its dated source. A recipient
    can make this report even when the deed belongs to another bearer. -/
def ReportsAsOwn (j : JudgmentScenario) (s : RenewalStage) : Prop :=
  (j.state s).recallIntact = true ∧ (j.lives (personNumber s)).state s.tick ≠ .ceased ∧
    j.injury.wrong ∈ j.claimsAsOwn s ∧ (j.before, j.injury.wrong) ∈ j.cites s

def RecognizesAsOwn (j : JudgmentScenario) (s : RenewalStage) : Prop :=
  HistoricalAuthorAt j s ∧ ReportsAsOwn j s

abbrev FirstPersonMoralOwnershipAt := RecognizesAsOwn

def FirstPersonMoralOwnership (j : JudgmentScenario) : Prop :=
  FirstPersonMoralOwnershipAt j j.afterStage

def RepentedAt (j : JudgmentScenario) (s : RenewalStage) : Prop :=
  FirstPersonMoralOwnershipAt j s ∧ j.injury.wrong ∈ j.grieves s ∧
    (j.state s).predatoryOrganization = false

/-- The giver of the returned affection is the offender, and the beloved is
    the actual victim of this deed. Consent to see her is the daughter's act. -/
def FreelyReturnedLove (j : JudgmentScenario) (t giver beloved : Nat) : Prop :=
  giver = j.injury.wrong.offender ∧ beloved = j.injury.wrong.victim ∧
    (j.lives giver).state t ≠ .ceased ∧ j.injury.wrong ∈ (j.relations t).evidence.freeAffection

def VoluntarySafeContact (j : JudgmentScenario) (t : Nat) : Prop :=
  ¬ j.contactEnforced t ∧ j.injury.wrong ∈ (j.relations t).evidence.consent ∧
    j.injury.wrong ∈ (j.relations t).evidence.safeContact ∧
    j.injury.wrong ∈ (j.relations t).evidence.actualContact

def SatisfiesDDFRestorativeJudgment (j : JudgmentScenario) : Prop :=
  (j.state j.before).predatoryOrganization = true ∧
  HistoricalAuthorAt j j.rebuilding ∧ ¬ RecognizesAsOwn j j.rebuilding ∧
  RepentedAt j j.afterStage ∧ (j.state j.afterStage).entrustmentForfeited = true ∧
  j.injury.wrong ∉ (j.relations j.afterStage.tick).evidence.office ∧
  ¬ j.contactEnforced j.afterStage.tick ∧
  (j.state j.afterStage).inCommunion = true ∧ (j.state j.victim).inCommunion = true ∧
  FreelyReturnedLove j j.afterStage.tick (personNumber j.afterStage) (personNumber j.victim) ∧
  (∃ t, j.before.tick ≤ t ∧ t ≤ j.afterStage.tick ∧ j.redress.EffectiveRedress j.lives j.injury t) ∧
  (j.injury.wrong ∈ (j.relations j.afterStage.tick).evidence.actualContact →
    VoluntarySafeContact j j.afterStage.tick)

/-- Even an accurate report and felt grief cannot supply the predecessor's
    dated authorship to a different bearer. -/
theorem replacement_cannot_own_predecessor_wrong (j : JudgmentScenario)
    (replaced : (j.state j.afterStage).bearerId ≠ (j.state j.before).bearerId) :
    ¬ FirstPersonMoralOwnership j := by
  intro owner
  have stock := (RenewalStage.lineage_iff_stock ..).1 owner.1.2.2
  apply replaced
  rw [j.numbered, j.numbered]
  simp only [personNumber, stock]

/-- Early rebuilding and later reconciliation have separate case records.
    Forgiveness at the early visit grants neither contact nor access. -/
def familyResponse (t : Nat) : RelationalResponse daughtersInjury.wrong :=
  let reunion : Set (Wrongdoing Nat Nat) := if 2 ≤ t then {daughtersInjury.wrong} else ∅
  ⟨false, ⟨{daughtersInjury.wrong}, reunion, reunion, reunion, reunion, reunion, ∅, ∅, ∅⟩⟩

noncomputable def motherDaughterWitness : JudgmentScenario where
  before := ⟨true, 0⟩
  rebuilding := ⟨true, 1⟩
  afterStage := ⟨true, 2⟩
  victim := ⟨false, 2⟩
  stagesOrdered := by decide
  jointAssessment := rfl
  state s := {
    bearerId := personNumber s
    predatoryOrganization := s.stock && decide (s.tick = 0)
    entrustmentForfeited := s.stock && decide (0 < s.tick)
    recallIntact := decide (s.tick ≠ 1)
    inCommunion := decide (1 < s.tick) }
  numbered _ := rfl
  lives := familyLives
  communionRecorded := by
    rintro ⟨_, t⟩
    by_cases early : t ≤ 1 <;> simp_all [familyLives, afterJudgment]
  healedDisposition := by
    rintro ⟨stock, t⟩
    cases t <;> simp
  injury := daughtersInjury
  authorBefore := rfl
  injuredNeighbor := rfl
  distinctPersons := by decide
  recordedActs s := {w | s = ⟨true, 0⟩ ∧ w = daughtersInjury.wrong}
  occurrence := ⟨rfl, rfl⟩
  claimsAsOwn s := {w | s.stock = true ∧ 2 ≤ s.tick ∧ w = daughtersInjury.wrong}
  cites s := {record | 2 ≤ s.tick ∧ record = (⟨true, 0⟩, daughtersInjury.wrong)}
  grieves s := {w | 2 ≤ s.tick ∧ w = daughtersInjury.wrong}
  relations := familyResponse
  contactParticipantsPresent t _ := ⟨family_member_present _ t, family_member_present _ t⟩
  contactEnforced _ := False
  redress := supportAccount.release daughtersRelease

private theorem mother_authored_at (n : Nat) :
    HistoricalAuthorAt motherDaughterWitness ⟨true, n⟩ :=
  ⟨motherDaughterWitness.occurrence, Nat.zero_le _, (RenewalStage.lineage_iff_stock ..).2 rfl⟩

/-- The very same mother cannot yet acknowledge the deed at the first visit.
    The later reunion records repentance, freely given maternal love, the
    daughter's consent, safety and actual contact. Office is still withheld. -/
theorem restorative_judgment_is_jointly_consistent :
    let j := motherDaughterWitness
    SatisfiesDDFRestorativeJudgment j ∧ FirstPersonMoralOwnership j ∧
    ¬ FirstPersonMoralOwnershipAt j j.rebuilding ∧
    Forgiveness (j.relations 1) ∧ j.injury.wrong ∉ (j.relations 1).evidence.actualContact ∧
    j.injury.wrong ∉ (j.relations 1).evidence.access ∧
    FreelyReturnedLove j 2 1 2 ∧ VoluntarySafeContact j 2 ∧ SafeReconciliation (j.relations 2) := by
  have owner : FirstPersonMoralOwnership motherDaughterWitness :=
    ⟨mother_authored_at 2, rfl, family_member_present 1 2, ⟨rfl, le_rfl, rfl⟩, le_rfl, rfl⟩
  have early : ¬ RecognizesAsOwn motherDaughterWitness motherDaughterWitness.rebuilding :=
    fun h => Bool.noConfusion h.2.1
  have love : FreelyReturnedLove motherDaughterWitness 2 1 2 :=
    ⟨rfl, rfl, family_member_present 1 2, rfl⟩
  have contact : VoluntarySafeContact motherDaughterWitness 2 := ⟨id, rfl, rfl, rfl⟩
  exact ⟨⟨rfl, mother_authored_at 1, early, ⟨owner, ⟨le_rfl, rfl⟩, rfl⟩, rfl,
    Set.notMem_empty _, id, rfl, rfl, love,
    ⟨1, by decide, by decide, waiver_alone_does_not_repair.2.2.2.2⟩, fun _ => contact⟩,
    owner, early, rfl, Set.notMem_empty _, Set.notMem_empty _,
    love, contact, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The early limitation of recall also blocks ownership in the presence of
    an otherwise accurate copied report. An unchanged predatory rule blocks repentance. -/
theorem limits_of_recognition_and_repentance (j : JudgmentScenario) (s : RenewalStage) :
    ((j.state s).recallIntact = false → ¬ FirstPersonMoralOwnershipAt j s) ∧
    ((j.state s).predatoryOrganization = true → ¬ RepentedAt j s) :=
  ⟨fun lost owns => Bool.noConfusion (lost.symm.trans owns.2.1),
    fun predatory repented => Bool.noConfusion (predatory.symm.trans repented.2.2)⟩

/-- Give a second bearer the mother's report, source and grief. These readings
    coincide at the same date, but the deed is attributable only to its author. -/
theorem copied_acknowledgment_does_not_confer_authorship :
    let j := { motherDaughterWitness with
      claimsAsOwn := fun s => motherDaughterWitness.claimsAsOwn ⟨true, s.tick⟩ }
    let author := j.afterStage
    let copy : RenewalStage := ⟨false, author.tick⟩
    j.claimsAsOwn copy = j.claimsAsOwn author ∧ j.cites copy = j.cites author ∧
      j.grieves copy = j.grieves author ∧ ReportsAsOwn j copy ∧
      FirstPersonMoralOwnershipAt j author ∧ ¬ FirstPersonMoralOwnershipAt j copy := by
  refine ⟨rfl, rfl, rfl, ⟨rfl, family_member_present 2 2, ⟨rfl, le_rfl, rfl⟩, le_rfl, rfl⟩,
    restorative_judgment_is_jointly_consistent.2.1, ?_⟩
  intro copied
  exact Bool.noConfusion ((RenewalStage.lineage_iff_stock ..).mp copied.1.2.2)

/-- Keeping her distance remains available to the daughter at the final visit,
    even with the same free affection, repentance, forgiveness and redress. -/
theorem restorative_judgment_with_protected_distance :
    ∃ j : JudgmentScenario, SatisfiesDDFRestorativeJudgment j ∧ Forgiveness (j.relations 2) ∧
      j.injury.wrong ∉ (j.relations 2).evidence.consent ∧
      j.injury.wrong ∉ (j.relations 2).evidence.actualContact ∧
      j.injury.wrong ∉ (j.relations 2).evidence.access ∧ ¬ VoluntarySafeContact j 2 := by
  let distant := { motherDaughterWitness with
    relations := fun t => { familyResponse t with evidence := { (familyResponse t).evidence with
      consent := ∅, safeContact := ∅, actualContact := ∅ } }
    contactParticipantsPresent := fun _ met => (Set.notMem_empty _ met).elim }
  obtain ⟨predatory, author, early, repented, forfeited, office, free, mother, daughter, love,
    receipt, _⟩ := restorative_judgment_is_jointly_consistent.1
  exact ⟨distant, ⟨predatory, author, early, repented, forfeited, office, free, mother, daughter,
    love, receipt, fun met => (Set.notMem_empty _ met).elim⟩, rfl, Set.notMem_empty _,
    Set.notMem_empty _, Set.notMem_empty _, fun contact => Set.notMem_empty _ contact.2.1⟩

inductive PowerKind where
  | attention | valuation | love
  deriving DecidableEq

@[ext] structure PowerToken where
  bearer : Nat
  kind : PowerKind
  serial : Nat
  deriving DecidableEq

structure PowersAtVisits where
  token : RenewalStage → PowerKind → PowerToken
  bearerAt : ∀ s k, (token s k).bearer = personNumber s
  kindAt : ∀ s k, (token s k).kind = k

/-- A token's serial distinguishes instances within a bearer and kind. The
    path preserves the bearer. Continuity of the serial is an additional warrant. -/
theorem particular_power_persists_on_path (powers : PowersAtVisits) (k : PowerKind)
    (warrant : ∀ s, (powers.token s.next k).serial = (powers.token s k).serial) {s t : RenewalStage}
    (path : Relation.ReflTransGen RenewalStage.history.step s t) : powers.token t k = powers.token s k := by
  induction path with
  | refl => rfl
  | @tail previous _ _ edge ih =>
    obtain rfl := edge
    apply Eq.trans _ ih
    exact PowerToken.ext ((powers.bearerAt previous.next k).trans (powers.bearerAt previous k).symm)
      ((powers.kindAt previous.next k).trans (powers.kindAt previous k).symm) (warrant previous)

/-- Two interpretations agree on the initial token, its bearer and its kind at
    every visit. Only the first transports that token to the healed mother. -/
theorem common_power_kind_does_not_identify_token (k : PowerKind) :
    let first := motherDaughterWitness.before
    let healed := motherDaughterWitness.afterStage
    ∃ kept renewed : PowersAtVisits, kept.token first k = renewed.token first k ∧
      (∀ s, (kept.token s k).bearer = (renewed.token s k).bearer ∧
        (kept.token s k).kind = (renewed.token s k).kind) ∧
      kept.token healed k = kept.token first k ∧ renewed.token healed k ≠ renewed.token first k := by
  let kept : PowersAtVisits := ⟨fun s kind => ⟨personNumber s, kind, 0⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  let renewed : PowersAtVisits := ⟨fun s kind => ⟨personNumber s, kind, s.tick⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨kept, renewed, rfl, fun _ => ⟨rfl, rfl⟩,
    particular_power_persists_on_path kept k (fun _ => rfl)
      (RenewalStage.reachable_from_birth motherDaughterWitness.afterStage),
    fun eq => Nat.noConfusion (congrArg PowerToken.serial eq)⟩

/-! ### Rival outcomes and their logical independence (Ch. 40 `c40-verdict`) -/

/-- A personal outcome is read from one assessed subject's postjudgment history.
    The history starts at judgment, while the person is still present. -/
abbrev FinalOutcome := MoralHistory

abbrev IsRestorative (o : FinalOutcome) := EventualReconciliation o
abbrev IsConditionalDestruction (o : FinalOutcome) := TerminalCessation o
abbrev IsEndlessPunishment (o : FinalOutcome) := PerpetualConsciousExclusion o

/-- The joint verdict concerns the two parties to this injury. Once the mother
    enters healed communion, no later visit on her lineage reinstates predation. -/
theorem restorative_judgment_persists_for_these_parties (j : JudgmentScenario)
    (restored : SatisfiesDDFRestorativeJudgment j) :
    IsRestorative (j.lives j.injury.wrong.offender) ∧ IsRestorative (j.lives j.injury.wrong.victim) ∧
    ∀ later, Relation.ReflTransGen RenewalStage.history.step j.afterStage later →
      (j.state later).predatoryOrganization = false := by
  obtain ⟨_, _, _, _, _, _, _, mother, daughter, love, _⟩ := restored
  have lasting (s : RenewalStage) (joined : (j.state s).inCommunion = true) :
      IsRestorative (j.lives (personNumber s)) := by
    have receives := (j.communionRecorded s).mp joined
    have tail := settled_state_lasts (h := j.lives (personNumber s)) (t := s.tick) (by simp [receives])
    rwa [receives] at tail
  refine ⟨love.1 ▸ lasting _ mother, j.injuredNeighbor.symm ▸ lasting _ daughter, ?_⟩
  intro later path
  obtain ⟨stock, dated⟩ := (RenewalStage.reachable_iff ..).mp path
  have same : personNumber later = personNumber j.afterStage := by simp [personNumber, stock]
  have entry := (j.communionRecorded _).mp mother
  apply j.healedDisposition later
  apply (j.communionRecorded later).mpr
  rw [same, (j.lives _).settled _ _ dated (by simp [entry]), entry]

/-- Two eventual verdicts on the same subject must agree at a common later date. -/
theorem eschatological_rivals_pairwise_exclusive (o : FinalOutcome) :
    ¬ (IsRestorative o ∧ IsConditionalDestruction o) ∧
    ¬ (IsRestorative o ∧ IsEndlessPunishment o) ∧
    ¬ (IsConditionalDestruction o ∧ IsEndlessPunishment o) :=
  ⟨fun ⟨a, b⟩ => PersonalState.noConfusion (lasting_state_unique a b),
   fun ⟨a, b⟩ => PersonalState.noConfusion (lasting_state_unique a b),
   fun ⟨a, b⟩ => PersonalState.noConfusion (lasting_state_unique a b)⟩

/-- Continued personal existence after judgment is compatible with exclusion. -/
theorem personal_continuance_does_not_entail_restoration :
    ∃ o : FinalOutcome, UnendingOntologicalSustenance o ∧ ¬ IsRestorative o ∧ IsEndlessPunishment o := by
  let o := afterJudgment .excluded
  have excluded := afterJudgment_lasts .excluded
  exact ⟨o, fun t => by cases t <;> exact fun h => PersonalState.noConfusion h,
    fun healed => (eschatological_rivals_pairwise_exclusive o).2.1 ⟨healed, excluded⟩, excluded⟩

/-- Conditional destruction allows the same person to appear at judgment.
    Cessation is later, and restricts every subsequent response and receipt. -/
theorem extinction_after_judgment :
    ∃ o : FinalOutcome, o.state 0 = .excluded ∧ IsConditionalDestruction o ∧
      ∀ t > 0, o.state t = .ceased ∧ o.response t = .unrecorded := by
  refine ⟨afterJudgment .ceased, rfl, afterJudgment_lasts _, ?_⟩
  intro t later
  cases t with
  | zero => omega
  | succ t => exact ⟨rfl, rfl⟩

/-- Even a fully funded shipment every day cannot give continuing care to a
    victim who ceases after receiving the first day's repair. -/
theorem repair_before_extinction_is_not_continuing_care :
    ∃ (lives : Nat → FinalOutcome) (s : FamilySchedule),
      IsConditionalDestruction (lives daughtersInjury.wrong.victim) ∧
      (∀ t, receivedSupport daughtersInjury ∈ s.delivered t) ∧
      ReceivesRedressAt lives daughtersInjury s 0 ∧
      ∀ k, ¬ ContinuingCareFrom lives daughtersInjury s k := by
  let lives (p : Nat) := if p = daughtersInjury.wrong.victim then afterJudgment .ceased
    else afterJudgment .communion
  let s : FamilySchedule := { supportSchedule with delivered := fun _ => [receivedSupport daughtersInjury] }
  have ends : IsConditionalDestruction (lives daughtersInjury.wrong.victim) := afterJudgment_lasts .ceased
  refine ⟨lives, s, ends, fun _ => List.mem_singleton_self _,
    ⟨by decide, _, List.mem_singleton_self _, support_effective _ (by simp [supportSchedule])⟩, ?_⟩
  intro k care
  exact (unending_sustenance_iff_no_cessation _).mp
    (recurring_redress_requires_victim_continuance (continuing_care_recurs care)) ends

inductive JudgedCreature where
  | human (individual : Nat)
  | adversary

def creatureHistory (adversary : MoralHistory) : JudgedCreature → MoralHistory
  | .human _ => afterJudgment .communion
  | .adversary => adversary

theorem universal_human_scope_does_not_entail_adversary_restoration :
    ∃ destiny : JudgedCreature → FinalOutcome,
      (∀ n, IsRestorative (destiny (.human n))) ∧
      IsEndlessPunishment (destiny .adversary) ∧ ¬ IsRestorative (destiny .adversary) := by
  obtain ⟨adverse, _, unrestored, punished⟩ := personal_continuance_does_not_entail_restoration
  exact ⟨creatureHistory adverse, fun _ => afterJudgment_lasts _, punished, unrestored⟩

/-- Every human has the very same dated history under both proposals. Grace
    reaches every creature in the first. The second admits an irreversible
    refusal by the adversary while the humans still reach communion. -/
theorem human_scope_leaves_a_possible_veto :
    ∃ actual rival : JudgedCreature → MoralHistory,
      UniversalEffectivePersuasion actual ∧ UR (toHistory actual) ∧
      (∀ n, actual (.human n) = rival (.human n)) ∧
      UR (toHistory rival ∘ JudgedCreature.human) ∧
      IrreversibleRefusalAt (rival .adversary) 0 ∧ IsEndlessPunishment (rival .adversary) := by
  obtain ⟨veto, _, excluded, _, _, fixed, _⟩ := irreversible_refusal_allows_distinct_destinies
  let actual := fun _ : JudgedCreature => afterJudgment .communion
  have grace : UniversalEffectivePersuasion actual := fun _ => ⟨0, rfl, rfl, 1, by decide, rfl⟩
  have restored : UR (toHistory actual) := fun p =>
    (settles_toHistory_iff actual p _).2 (universal_persuasion_restores_each grace p)
  exact ⟨actual, creatureHistory veto, grace, restored, fun _ => rfl,
    fun n => (settles_toHistory_iff (creatureHistory veto) (.human n) _).2 (afterJudgment_lasts _),
    fixed, excluded⟩

/-! ### The field-removal analogy (Ch. 40, line 68, citing Ch. 7, lines 80 to 84) -/

namespace Landau

open DDF.Foundations.DynamicalSystemsAndControl

/-- Chapter 7 uses the shared potential with quadratic coefficient -1 and quartic coefficient 1. -/
noncomputable abbrev energy := V

theorem zero_field_wells_have_equal_depth :
    energy 0 (-1) = -(1 / 4) ∧ energy 0 1 = -(1 / 4) ∧
    ∀ m, energy 0 1 ≤ energy 0 m := by
  obtain ⟨left, right, lower⟩ := zero_field_global_minima
  exact ⟨left.trans (by norm_num), right.trans (by norm_num), fun m => right.trans_le (lower m)⟩

theorem zero_field_minimum_iff (m : ℝ) :
    IsMinOn (energy 0) Set.univ m ↔ m = -1 ∨ m = 1 := zero_field_minimizer_iff m

theorem positive_orientation_lower_iff_residual_bias (field m : ℝ) (positive : 0 < m) :
    energy field m < energy field (-m) ↔ 0 < field := field_bias_iff positive field

/-- Both derivatives are evaluated at the same stationary point of the same potential. -/
theorem fold_field_squared (m field : ℝ) (stationary : m ^ 3 - m - field = 0)
    (zeroCurvature : 3 * m ^ 2 - 1 = 0) : 27 * field ^ 2 = 4 :=
  DDF.Foundations.DynamicalSystemsAndControl.fold_field_squared
    ((hasDerivAt_V field m).deriv.trans stationary)
    ((landau_curvature field m).deriv.trans zeroCurvature)

theorem increasing_branch_threshold {m field : ℝ} (negative : m < 0)
    (stationary : deriv (energy field) m = 0) (fold : deriv (deriv (energy field)) m = 0) :
    field = 2 / (3 * Real.sqrt 3) := negative_fold_field negative stationary fold

/-- After removal of the field, a gradient trajectory released below the
    central barrier cannot cross zero. Either orientation can be retained. -/
theorem orientation_after_field_removal {x : ℝ → ℝ} {release t mobility : ℝ}
    (later : release ≤ t) (mobile : 0 ≤ mobility)
    (flow : ∀ u ∈ Set.Icc release t, HasDerivAt x (-mobility * deriv (energy 0) (x u)) u)
    (below : energy 0 (x release) < energy 0 0) :
    (0 < x release → 0 < x t) ∧ (x release < 0 → x t < 0) := by
  have rate (u) (hu : u ∈ Set.Icc release t) := hasDerivAt_gradient_energy (flow u hu)
  have descends : AntitoneOn (fun u => energy 0 (x u)) (Set.Icc release t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc release t)
    · exact fun u hu => (rate u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (rate u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(rate u (interior_subset hu)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr mobile) (sq_nonneg _)
  have noCross : 0 ∉ x '' Set.Icc release t := by
    rintro ⟨u, hu, atZero⟩
    have bound := descends (Set.left_mem_Icc.mpr later) hu hu.1
    change energy 0 (x u) ≤ energy 0 (x release) at bound
    rw [atZero] at bound
    exact below.not_ge bound
  have continuous : ContinuousOn x (Set.Icc release t) :=
    fun u hu => (flow u hu).continuousAt.continuousWithinAt
  constructor
  · intro positive
    by_contra! nonpositive
    exact noCross (intermediate_value_Icc' later continuous ⟨nonpositive, positive.le⟩)
  · intro negative
    by_contra! nonnegative
    exact noCross (intermediate_value_Icc later continuous ⟨negative.le, nonnegative⟩)

end Landau

/-! ### Saving belonging, recognition and further service (Ch. 41) -/

/-- Whether a person has received the gift and what that person has achieved
    are independent inputs to a proposed rule of admission. The two laws state
    the chapter's theological premises about the ground of saving belonging. -/
structure GiftGroundedStanding (Work : Type) where
  admits : Bool → Work → Prop
  giftSuffices : ∀ work, admits true work
  giftNecessary : ∀ received work, admits received work → received = true

theorem achievement_never_purchases_saving_belonging {Work : Type}
    (rule : GiftGroundedStanding Work) (a b : Work) :
    (∀ received, rule.admits received a ↔ rule.admits received b) ∧
    ¬ rule.admits false a ∧ rule.admits true b := by
  have withGift {received : Bool} {x y : Work} (admitted : rule.admits received x) :
      rule.admits received y := by
    rw [rule.giftNecessary received x admitted]
    exact rule.giftSuffices y
  exact ⟨fun _ => ⟨withGift, withGift⟩,
    fun h => Bool.noConfusion (rule.giftNecessary false a h), rule.giftSuffices b⟩

/-- A faithful act records who actually served whom under which commission. -/
structure ServiceAct (Person Charge : Type) where
  worker : Person
  neighbor : Person
  charge : Charge
  deriving DecidableEq

abbrev ServiceHistory (Person Charge : Type) := Nat → ServiceAct Person Charge → Prop

/-- Healing at a given time can open an entirely different future of action.
    Earlier occurrences remain in the lived history. -/
def historyAfterHealing {Person Charge : Type} (healingTime : Nat)
    (earlier later : ServiceHistory Person Charge) : ServiceHistory Person Charge :=
  fun time act => if time < healingTime then earlier time act else later time act

inductive ServiceEntryKind where
  | entrusted | performed
  deriving DecidableEq

/-- Both entrusting a particular neighbor's care and carrying it out are dated
    occurrences. A history can contain the first entry without the second. -/
structure ServiceEntry (Person Charge : Type) where
  date : Nat
  kind : ServiceEntryKind
  act : ServiceAct Person Charge
  deriving DecidableEq

def serviceRecord {Person Charge : Type} (entries : List (ServiceEntry Person Charge)) :
    JusticeRedressAndFinality.ServiceHistory Person (Person × Charge) where
  entrusted t p := {d | ⟨t, .entrusted, ⟨p, d.1, d.2⟩⟩ ∈ entries}
  performed t p := {d | ⟨t, .performed, ⟨p, d.1, d.2⟩⟩ ∈ entries}

/-- Appending any chronologically admissible entries preserves every earlier
    entrustment and performance, including those of other workers or neighbors. -/
theorem later_entries_preserve_service_record {Person Charge : Type}
    (past future : List (ServiceEntry Person Charge)) (cutoff : Nat)
    (later : ∀ e ∈ future, cutoff < e.date) :
    PreservesPastThrough (serviceRecord (past ++ future)) (serviceRecord past) cutoff := by
  intro t ht
  have atDate (kind) (a : ServiceAct Person Charge) :
      (⟨t, kind, a⟩ : ServiceEntry Person Charge) ∈ past ++ future ↔
        (⟨t, kind, a⟩ : ServiceEntry Person Charge) ∈ past := by
    have absent : (⟨t, kind, a⟩ : ServiceEntry Person Charge) ∉ future :=
      fun mem => ht.not_gt (later _ mem)
    simp [absent]
  constructor <;> funext p <;> apply Set.ext <;> intro d <;> exact atDate _ _

/-- The worker can undertake any later work. Whether this specific care was
    owed and missed at an earlier occasion is invariant under all such futures. -/
theorem neglect_invariant_under_later_service {Person Charge : Type}
    (past future : List (ServiceEntry Person Charge)) {missed cutoff : Nat}
    (earlier : missed ≤ cutoff) (later : ∀ e ∈ future, cutoff < e.date)
    (a : ServiceAct Person Charge) :
    HistoricalLoss (serviceRecord (past ++ future)) missed a.worker (a.neighbor, a.charge) ↔
      HistoricalLoss (serviceRecord past) missed a.worker (a.neighbor, a.charge) :=
  historical_loss_invariant (later_entries_preserve_service_record past future cutoff later)
    earlier a.worker (a.neighbor, a.charge)

theorem later_healing_cannot_undo_neglect {Person Charge : Type}
    (past future : List (ServiceEntry Person Charge)) {missed cutoff now : Nat}
    (a : ServiceAct Person Charge) (earlier : missed ≤ cutoff)
    (ordered : ∀ e ∈ future, cutoff < e.date)
    (neglect : HistoricalLoss (serviceRecord past) missed a.worker (a.neighbor, a.charge))
    (served : ⟨now, .performed, a⟩ ∈ future) :
    missed < now ∧ HistoricalLoss (serviceRecord (past ++ future)) missed a.worker (a.neighbor, a.charge) ∧
      (a.neighbor, a.charge) ∈ (serviceRecord (past ++ future)).performed now a.worker :=
  ⟨earlier.trans_lt (ordered _ served),
   (neglect_invariant_under_later_service past future earlier ordered a).mpr neglect,
   List.mem_append_right _ served⟩

structure Vocation (Person Charge : Type) where
  receivedGift : Person → Bool
  priorHolder : Charge → Option Person
  holderAfterJudgment : Nat → Charge → Option Person
  groundsForRemoval : Person → Charge → Set (Wrongdoing Person Nat)
  proportionateAt : Nat → Charge → Wrongdoing Person Nat → Prop
  faithfulService : ServiceHistory Person Charge
  recognizes : Nat → ServiceAct Person Charge → Prop
  recognitionIsTruthful : ∀ t a, recognizes t a → faithfulService t a

/-- This strong form of forfeiture requires a continuing charge with a
    different incumbent at every subsequent stage and a warranted removal. -/
def Vocation.LastinglyTransferred {Person Charge : Type} (v : Vocation Person Charge)
    (charge : Charge) (former successor : Person) : Prop :=
  former ≠ successor ∧ v.priorHolder charge = some former ∧
    ∃ reason ∈ v.groundsForRemoval former charge, reason.offender = former ∧
      ∀ t, v.proportionateAt t charge reason ∧ v.holderAfterJudgment t charge = some successor

inductive Steward where
  | former
  | successor
  deriving DecidableEq

inductive Commission where
  | provision
  | teaching
  | visiting
  deriving DecidableEq

namespace VocationExample

def teaching : ServiceAct Steward Commission := ⟨.former, .successor, .teaching⟩
def neglectedCare : ServiceAct Steward Commission := ⟨.former, .successor, .provision⟩
def priorCare : ServiceAct Steward Commission := ⟨.successor, .former, .visiting⟩
def newProvision : ServiceAct Steward Commission := ⟨.successor, .former, .provision⟩

def diversionOfProvision : Wrongdoing Steward Nat := ⟨.former, .successor, 0⟩

/-- The successor already cared for the neighbor before receiving the charge.
    The former holder exercises a fresh commission after the transfer. -/
def pastService : ServiceHistory Steward Commission := fun t a => t = 0 ∧ a = priorCare
def newService : ServiceHistory Steward Commission := fun _ a => a = teaching ∨ a = newProvision

def vocation : Vocation Steward Commission where
  receivedGift _ := true
  priorHolder
    | .provision => some .former
    | .teaching => none
    | .visiting => some .successor
  holderAfterJudgment _ c := some (match c with
    | .provision => .successor
    | .teaching => .former
    | .visiting => .successor)
  groundsForRemoval p c := {w | p = .former ∧ c = .provision ∧ w = diversionOfProvision}
  proportionateAt _ c w := c = .provision ∧ w = diversionOfProvision
  faithfulService := historyAfterHealing 1 pastService newService
  recognizes t a := (t = 0 ∧ a = priorCare) ∨ (0 < t ∧ a = teaching)
  recognitionIsTruthful := by
    intro t a h
    rcases h with ⟨rfl, rfl⟩ | ⟨positive, rfl⟩
    · exact ⟨rfl, rfl⟩
    · simp [historyAfterHealing, show ¬ t < 1 by omega, newService]

def standing : GiftGroundedStanding (Nat → ServiceAct Steward Commission → Prop) where
  admits received _ := received = true
  giftSuffices _ := rfl
  giftNecessary _ _ := id

/-- Evaluate both workers under the same admission rule using each one's own
    enacted service. Recognition, forfeiture and active service are tested on
    the same history and allocation of charges. -/
def belongs (p : Steward) : Prop :=
  standing.admits (vocation.receivedGift p) (fun t a => a.worker = p ∧ vocation.faithfulService t a)

theorem equal_standing_and_differentiated_entrusted_service :
    (∀ p, belongs p) ∧
    vocation.recognizes 0 priorCare ∧ ¬ vocation.recognizes 0 neglectedCare ∧
    vocation.LastinglyTransferred .provision .former .successor ∧
    vocation.priorHolder .teaching = none ∧
    (∀ t, vocation.holderAfterJudgment t .teaching = some .former) ∧
    ¬ vocation.faithfulService 0 neglectedCare ∧
    vocation.faithfulService 1 teaching ∧ vocation.recognizes 1 teaching ∧
    vocation.faithfulService 1 newProvision := by
  have omitted : ¬ vocation.faithfulService 0 neglectedCare := by
    intro h
    exact (by decide : neglectedCare ≠ priorCare) h.2
  exact ⟨fun _ => rfl, Or.inl ⟨rfl, rfl⟩,
    fun h => omitted (vocation.recognitionIsTruthful _ _ h),
    ⟨by decide, rfl, diversionOfProvision, ⟨rfl, rfl, rfl⟩, rfl,
      fun _ => ⟨⟨rfl, rfl⟩, rfl⟩⟩, rfl, fun _ => rfl,
    omitted, Or.inl rfl, Or.inr ⟨by decide, rfl⟩, Or.inr rfl⟩

/-- An assigned visit is missed and care for the same neighbor is given later.
    The worker had a duty that day, but held no continuing office. -/
theorem omission_alone_does_not_warrant_lasting_forfeiture :
    ∃ (entries : List (ServiceEntry Steward Commission)) (v : Vocation Steward Commission),
      HistoricalLoss (serviceRecord entries) 0 .former (.successor, .provision) ∧
      (.successor, .provision) ∈ (serviceRecord entries).performed 1 .former ∧
      (∀ t a, v.faithfulService t a ↔ ⟨t, .performed, a⟩ ∈ entries) ∧
      (∀ c, v.priorHolder c = none) ∧ ¬ ∃ c p, v.LastinglyTransferred c .former p := by
  let earlier : List (ServiceEntry Steward Commission) := [⟨0, .entrusted, neglectedCare⟩]
  let later : List (ServiceEntry Steward Commission) := [⟨1, .performed, neglectedCare⟩]
  let noOffice : Vocation Steward Commission := {
    receivedGift := vocation.receivedGift
    priorHolder _ := none
    holderAfterJudgment _ _ := none
    groundsForRemoval _ _ := ∅
    proportionateAt _ _ _ := False
    faithfulService t a := ⟨t, .performed, a⟩ ∈ earlier ++ later
    recognizes t a := ⟨t, .performed, a⟩ ∈ earlier ++ later
    recognitionIsTruthful _ _ := id }
  have repair := later_healing_cannot_undo_neglect earlier later (missed := 0) (cutoff := 0)
    (now := 1) neglectedCare le_rfl
    (by intro e he; obtain rfl := List.mem_singleton.mp he; decide)
    ⟨List.mem_singleton_self _, fun h => ServiceEntryKind.noConfusion
      (congrArg ServiceEntry.kind (List.mem_singleton.mp h))⟩ (List.mem_singleton_self _)
  refine ⟨earlier ++ later, noOffice, repair.2.1, repair.2.2, fun _ _ => Iff.rfl, fun _ => rfl, ?_⟩
  rintro ⟨c, p, transfer⟩
  have impossible : (none : Option Steward) = some .former := transfer.2.1
  cases impossible

end VocationExample

end DDF.IdentityAndFinality
