import DDF.UnifiedReality.MetaphysicsAndTheology.ComparativeTraditionsMatrix
import DDF.Rivals.AugustinianReformedECT
import DDF.Reality.TypedBridgeConstitution

/-!
# Covenant realism, Christology, finality and agency

This finite context in systems theology uses the sixteen doctrinal profiles of
the comparative matrix. Nine of its ten core questions retain their original
single-carrier interpretation. R8a asks what grounds moral goodness, whether
there are personal claimants, and whether their claims enter covenant judgment.
The ECT household supplies a concrete interpretation of reason-governed judgment.
The classification of its divine nature is a profile commitment.

The Christology coordinate records only attested stances. The matrix specifies
neither Christological provenance for its open-process row nor a Christology for
inert deism. An empty observation records this in both cases. On the finality
coordinate an open choice, a commitment to cessation, and a hope of restoration
have distinct readings even when their operational engine vectors coincide.
-/

namespace DDF.UnifiedReality.MetaphysicsAndTheology.OrthogonalTraditionsAxis

open ComparativeTraditionsMatrix
open CompleteAttributeLadderAndSixEngineUnification (AttributeRung)
open SingleCarrierAttributeLadderAndHingeExtensions (RungAt)
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)
open DDF.Rivals.AugustinianReformedECT

set_option genSizeOfSpec false
set_option genInjectivity false

inductive CoreAttributeRung where
  | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8a | r9
  deriving DecidableEq, Repr

instance : Fintype CoreAttributeRung where
  elems := {.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8a, .r9}
  complete r := by cases r <;> decide

/-- R8a has its own interpretation. Each other rung names its original question. -/
def inheritedRung : CoreAttributeRung → Option AttributeRung
  | .r0 => some .r0_somethingExists
  | .r1 => some .r1_existentialDependence
  | .r2 => some .r2_aseity
  | .r3 => some .r3_unity
  | .r4 => some .r4_necessity
  | .r5 => some .r5_simplicityPureActAndAdequacy
  | .r6 => some .r6_modalSovereignty
  | .r7 => some .r7_intelligenceAndElectiveAgency
  | .r8a => none
  | .r9 => some .r9_freeContingentFlourishingCosmos

inductive MoralGround where
  | intrinsicRationalLove | sovereignFiat | unengagedCreator | noPersonalCreator
  deriving DecidableEq, Repr

def moralGround : TraditionStream → MoralGround
  | .islamicAshariVoluntarist => .sovereignFiat
  | .inertDeism => .unengagedCreator
  | .advaitaNonDualism | .theravadaBuddhism | .naturalisticMoralRealism => .noPersonalCreator
  | _ => .intrinsicRationalLove

inductive BearerStanding where
  | createdCovenantClaimant | createdWithoutEngagement | noCreatorBearerRelation
  deriving DecidableEq, Repr

/-- The middle case grants deism created persons. The first case also grants
the Ashari profile personal standing under divine judgment. -/
def bearerStanding (s : TraditionStream) : BearerStanding :=
  match streamFamily s with
  | .christian | .abrahamicSibling => .createdCovenantClaimant
  | .nonAbrahamicAndPhilosophical =>
    if s = .inertDeism then .createdWithoutEngagement else .noCreatorBearerRelation

/-- A norm grounded in the creator's rational and loving nature, together
with real created persons whose claims belong to covenant judgment. -/
def covenantRealism (s : TraditionStream) : Bool :=
  moralGround s == .intrinsicRationalLove && bearerStanding s == .createdCovenantClaimant

def coreMask (s : TraditionStream) (r : CoreAttributeRung) : Bool :=
  match inheritedRung r with
  | some old => streamRungMask s old
  | none => covenantRealism s

def coreLadder (s : TraditionStream) : Finset CoreAttributeRung :=
  Finset.univ.filter (fun r => coreMask s r = true)

theorem inherited_core_realization (s : TraditionStream) (r : CoreAttributeRung)
    (old : AttributeRung) (h : inheritedRung r = some old) :
    coreMask s r = true ↔ RungAt (streamCosmosWitness s) old := by
  simpa only [coreMask, h] using (all_16_stream_rung_masks_realized_on_single_carrier.1 s old).symm

inductive CreatorChristology where
  | incarnateSource | commissionedAgent | nonChristianAbrahamic | nonTheistic
  deriving DecidableEq, Repr

def christology (s : TraditionStream) : Finset CreatorChristology :=
  match s with
  | .augustinianReformedECT => {.incarnateSource}
  | .classicalRabbinicMaimonideanJudaism | .islamicMutaziliRationalist
  | .islamicMaturidiKalam | .islamicAshariVoluntarist => {.nonChristianAbrahamic}
  | .advaitaNonDualism | .theravadaBuddhism | .naturalisticMoralRealism => {.nonTheistic}
  | _ =>
    match streamHinge3Stance s with
    | .incarnateSource => {.incarnateSource}
    | .commissionedAgent => {.commissionedAgent}
    | .notApplicable => ∅

inductive FinalityBranch where
  | openVoluntary | classicalECT | conditionalism | hopefulRestorative | notApplicable
  deriving DecidableEq, Repr

def finality (s : TraditionStream) : FinalityBranch :=
  if s = .augustinianReformedECT then .classicalECT else
    match streamHinge4Stance s with
    | .openVoluntary => .openVoluntary
    | .reconciledFinality => .hopefulRestorative
    | .voluntaryRefusalOrCessation => .conditionalism
    | .notApplicable => .notApplicable

inductive Agency where
  | synergisticFullSixEngines | monergisticCompatibilist | persuasiveNonSovereign | obstructedCore
  deriving DecidableEq, Repr

def agency (s : TraditionStream) : Agency :=
  match s with
  | .augustinianReformedECT => .monergisticCompatibilist
  | .openProcessChristian => .persuasiveNonSovereign
  | _ =>
    let m := streamOperationalMechanism s
    if m.hasGuaranteedRespiteEscape && m.hasConditionalBayesOpt then
      .synergisticFullSixEngines
    else .obstructedCore

def streamAxes (s : TraditionStream) :=
  (coreLadder s, christology s, finality s, agency s)

def niceneSynergists : Finset TraditionStream :=
  {.easternOrthodoxSynergist, .romanCatholicThomistSynergist, .wesleyanArminianSynergist,
   .patristicRestorativeUniversalist, .conditionalistAnnihilationistChristian}

def classicalNicene : Finset TraditionStream := insert .augustinianReformedECT niceneSynergists

def nonNiceneCore : Finset TraditionStream :=
  {.unitarianCommissionedAgentChristian, .classicalRabbinicMaimonideanJudaism,
   .islamicMutaziliRationalist, .islamicMaturidiKalam}

def rationalCore := classicalNicene ∪ nonNiceneCore

def obstructed : Finset TraditionStream :=
  {.openProcessChristian, .islamicAshariVoluntarist, .advaitaNonDualism,
   .theravadaBuddhism, .inertDeism, .naturalisticMoralRealism}

theorem core_partition_exact :
    (Finset.univ.filter (fun s => coreLadder s = Finset.univ)) = rationalCore ∧
    (Finset.univ \ rationalCore) = obstructed ∧
    Disjoint classicalNicene nonNiceneCore ∧ classicalNicene.card = 6 ∧
    nonNiceneCore.card = 4 ∧ rationalCore.card = 10 ∧ obstructed.card = 6 ∧
    Fintype.card CoreAttributeRung = 10 := by decide +kernel

theorem classical_nicene_all_ten (s : TraditionStream) (hs : s ∈ classicalNicene)
    (r : CoreAttributeRung) : coreMask s r = true := by
  have hmem : s ∈ Finset.univ.filter (fun t => coreLadder t = Finset.univ) :=
    core_partition_exact.1 ▸ Finset.mem_union_left _ hs
  have hr : r ∈ coreLadder s := (Finset.mem_filter.mp hmem).2 ▸ Finset.mem_univ r
  exact (Finset.mem_filter.mp hr).2

/-- Exact failed-rung sets certify both obstructions and the surviving strengths. -/
theorem obstruction_masks_exact :
    Finset.univ \ coreLadder .islamicAshariVoluntarist = {.r8a, .r9} ∧
    Finset.univ \ coreLadder .inertDeism = {.r8a, .r9} ∧
    Finset.univ \ coreLadder .openProcessChristian = {.r3, .r5, .r6} ∧
    Finset.univ \ coreLadder .advaitaNonDualism = {.r1, .r6, .r7, .r8a, .r9} ∧
    Finset.univ \ coreLadder .theravadaBuddhism = {.r2, .r3, .r4, .r5, .r6, .r7, .r8a, .r9} ∧
    coreLadder .naturalisticMoralRealism = coreLadder .theravadaBuddhism := by decide +kernel

/-- A fixed account determines the entire punitive trace in every just execution.
This quantifies over all histories, including executions outside the household. -/
theorem justice_fixes_execution (a : Account) (l m : Life)
    (hl : Justice a l) (hm : Justice a m) (t : ℕ) :
    l.collected t = m.collected t ∧ l.punished t = m.punished t := by
  have step (n : ℕ) (hc : l.collected n = m.collected n) : l.punished n = m.punished n := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hp
      exact hm.prompt n (hc ▸ hl.limited n hp)
    · intro hp
      exact hl.prompt n (hc.symm ▸ hm.limited n hp)
  induction t with
  | zero => exact ⟨rfl, step 0 rfl⟩
  | succ n ih =>
    have hc : l.collected (n + 1) = m.collected (n + 1) := by
      change l.collected n + (l.punished n).toNat = m.collected n + (m.punished n).toNat
      rw [ih.1, ih.2]
    exact ⟨hc, step (n + 1) hc⟩

/-- Two distinct represented persons, a common justice rule, opposite outcomes,
and the exact E1 through E6 mask on the same tradition row. -/
theorem augustinian_realism_and_operational_witness :
    coreMask .augustinianReformedECT .r8a = true ∧
    streamRungMask .augustinianReformedECT .r8_goodnessAndNonCoerciveLove = false ∧
    (List.finRange 6).map (streamEnginePattern .augustinianReformedECT) =
      [true, false, true, false, true, false] ∧
    agency .augustinianReformedECT = .monergisticCompatibilist ∧
    finality .augustinianReformedECT = .classicalECT ∧
    ∃ p q : Kin, p ≠ q ∧ household.representedDescendant p ∧ household.representedDescendant q ∧
      (∀ k, Justice (familyAccount .infiniteDignity k) (familyLife .infiniteDignity k)) ∧
      ECT (familyLife .infiniteDignity p) ∧
      ∀ t, (familyLife .infiniteDignity q).restored t ∧
        (familyLife .infiniteDignity q).punished t = false := by
  obtain ⟨order, _, ⟨hne, represented⟩, eternal, _, restored⟩ :=
    both_grounds_have_models .infiniteDignity
  exact ⟨rfl, rfl, by decide, rfl, rfl, .uncovered, .beneficiary, hne,
    (represented _ (by decide)).1, (represented _ (by decide)).1,
    order.justice, eternal, restored⟩

def coreH3Profile (s : TraditionStream) : Finset CoreAttributeRung × Bool :=
  (coreLadder s, decide (.incarnateSource ∈ christology s))

/-- Pull back the componentwise order along the joint observation. -/
@[instance_reducible] def coreH3Preorder : Preorder TraditionStream := Preorder.lift coreH3Profile

theorem nicene_core_strictly_dominates_non_nicene_on_core_plus_h3 :
    (∀ n ∈ classicalNicene, ∀ s : TraditionStream, coreH3Preorder.le s n) ∧
    (∀ n ∈ classicalNicene, ∀ s ∈ nonNiceneCore, coreH3Preorder.lt s n) := by
  have topRow (n : TraditionStream) (hn : n ∈ classicalNicene) :
      coreH3Profile n = (Finset.univ, true) := by
    cases n <;> first | exact absurd hn (by decide) | decide
  have otherRow (s : TraditionStream) (hs : s ∈ nonNiceneCore) :
      coreH3Profile s = (Finset.univ, false) := by
    cases s <;> first | exact absurd hs (by decide) | decide
  constructor
  · intro n hn s
    change coreH3Profile s ≤ coreH3Profile n
    rw [topRow n hn]
    exact ⟨Finset.subset_univ _, le_top⟩
  · intro n hn s hs
    change coreH3Profile s < coreH3Profile n
    rw [topRow n hn, otherRow s hs]
    exact lt_of_le_not_ge ⟨le_rfl, by decide⟩ (fun h => (by decide : ¬ true ≤ false) h.2)

/-- Hinge 4 can concern voluntary response even when a row selects one endpoint. -/
def voluntaryBranch : FinalityBranch → Bool
  | .openVoluntary | .hopefulRestorative | .conditionalism => true
  | .classicalECT | .notApplicable => false

theorem nicene_finality_agency_exact :
    classicalNicene.filter (fun s => streamPassesFullCore s = true) = niceneSynergists ∧
    classicalNicene.filter (fun s => agency s = .synergisticFullSixEngines ∧
      voluntaryBranch (finality s) = true) = niceneSynergists ∧
    classicalNicene.filter (fun s => agency s = .monergisticCompatibilist ∧
      finality s = .classicalECT) = {.augustinianReformedECT} ∧
    niceneSynergists.card = 5 ∧
    niceneSynergists.filter (fun s => finality s = .openVoluntary) =
      {.easternOrthodoxSynergist, .romanCatholicThomistSynergist, .wesleyanArminianSynergist} ∧
    finality .conditionalistAnnihilationistChristian = .conditionalism ∧
    finality .patristicRestorativeUniversalist = .hopefulRestorative := by decide +kernel

theorem christology_fibers_exact :
    Finset.univ.filter (fun s => .incarnateSource ∈ christology s) = classicalNicene ∧
    Finset.univ.filter (fun s => .commissionedAgent ∈ christology s) =
      {.unitarianCommissionedAgentChristian} ∧
    Finset.univ.filter (fun s => .nonChristianAbrahamic ∈ christology s) =
      {.classicalRabbinicMaimonideanJudaism, .islamicMutaziliRationalist,
       .islamicMaturidiKalam, .islamicAshariVoluntarist} ∧
    Finset.univ.filter (fun s => .nonTheistic ∈ christology s) =
      {.advaitaNonDualism, .theravadaBuddhism, .naturalisticMoralRealism} ∧
    Finset.univ.filter (fun s => christology s = ∅) = {.openProcessChristian, .inertDeism} := by
  decide +kernel

/-- Either E6 or the conjunction E2 and E4 recovers the old full-core
classifier on all sixteen rows. The individual conjuncts have different
counterexamples. -/
theorem respite_engine_implications_exact :
    (∀ s, (streamPassesFullCore s = true ↔
        streamEnginePattern s 1 = true ∧ streamEnginePattern s 3 = true) ∧
      streamPassesFullCore s = streamEnginePattern s 5 ∧
      streamPassesFullCore s = streamPassesAllEngines s) ∧
    (streamEnginePattern .islamicAshariVoluntarist 1 = true ∧
      streamPassesFullCore .islamicAshariVoluntarist = false) ∧
    (streamEnginePattern .openProcessChristian 3 = true ∧
      streamPassesFullCore .openProcessChristian = false) := by
  refine ⟨?_, by decide, by decide⟩
  intro s
  cases s <;> decide

/-! ## Formal concepts of the seventeen observed attributes -/

inductive OrthAttribute where
  | core (r : CoreAttributeRung)
  | niceneIncarnation | synergisticAgency | openVoluntary | sixEngineRespite
  | classicalECT | conditionalFinality | restorativeHope
  deriving DecidableEq, Repr

/-- Column order for the finite intersection enumeration. -/
def columns : List OrthAttribute :=
  [.core .r0, .core .r1, .core .r2, .core .r3, .core .r4, .core .r5, .core .r6,
   .core .r7, .core .r8a, .core .r9, .niceneIncarnation, .synergisticAgency,
   .openVoluntary, .sixEngineRespite, .classicalECT, .conditionalFinality, .restorativeHope]

instance : Fintype OrthAttribute where
  elems := columns.toFinset
  complete a := by
    cases a with
    | core r => cases r <;> decide
    | _ => decide

def incidence (s : TraditionStream) : OrthAttribute → Bool
  | .core r => coreMask s r
  | .niceneIncarnation => decide (.incarnateSource ∈ christology s)
  | .synergisticAgency => agency s == .synergisticFullSixEngines
  | .openVoluntary => finality s == .openVoluntary
  | .sixEngineRespite => streamPassesAllEngines s
  | .classicalECT => finality s == .classicalECT
  | .conditionalFinality => finality s == .conditionalism
  | .restorativeHope => finality s == .hopefulRestorative

def row (s : TraditionStream) : Finset OrthAttribute := Finset.univ.filter (incidence s · = true)

def intent (S : Finset TraditionStream) : Finset OrthAttribute :=
  Finset.univ.filter fun a => ∀ s ∈ S, a ∈ row s

def extent (B : Finset OrthAttribute) : Finset TraditionStream :=
  Finset.univ.filter fun s => B ⊆ row s

@[simp] theorem mem_intent {S : Finset TraditionStream} {a : OrthAttribute} :
    a ∈ intent S ↔ ∀ s ∈ S, a ∈ row s := by simp [intent]

@[simp] theorem mem_extent {B : Finset OrthAttribute} {s : TraditionStream} :
    s ∈ extent B ↔ B ⊆ row s := by simp [extent]

theorem intent_extent_galois (S : Finset TraditionStream) (B : Finset OrthAttribute) :
    S ⊆ extent B ↔ B ⊆ intent S := by
  constructor
  · intro h a ha
    exact mem_intent.mpr fun s hs => mem_extent.mp (h hs) ha
  · intro h s hs
    exact mem_extent.mpr fun a ha => mem_intent.mp (h ha) s hs

theorem derivations_antitone : Antitone intent ∧ Antitone extent := by
  constructor
  · intro S T h a ha
    exact mem_intent.mpr fun s hs => mem_intent.mp ha s (h hs)
  · intro B C h s hs
    exact mem_extent.mpr (h.trans (mem_extent.mp hs))

theorem double_derivation_extensive (S : Finset TraditionStream) (B : Finset OrthAttribute) :
    S ⊆ extent (intent S) ∧ B ⊆ intent (extent B) :=
  ⟨(intent_extent_galois ..).2 (by rfl), (intent_extent_galois ..).1 (by rfl)⟩

theorem extent_intent_extent (B : Finset OrthAttribute) : extent (intent (extent B)) = extent B :=
  Finset.Subset.antisymm (derivations_antitone.2 (double_derivation_extensive ∅ B).2)
    (double_derivation_extensive (extent B) B).1

theorem intent_extent_intent (S : Finset TraditionStream) : intent (extent (intent S)) = intent S :=
  Finset.Subset.antisymm (derivations_antitone.1 (double_derivation_extensive S ∅).1)
    (double_derivation_extensive S (intent S)).2

/-- Every valid positive implication is read directly from the closed intent. -/
theorem implication_iff_closure (B C : Finset OrthAttribute) :
    (∀ s, B ⊆ row s → C ⊆ row s) ↔ C ⊆ intent (extent B) := by
  rw [← intent_extent_galois]
  constructor
  · exact fun h _ hs => mem_extent.mpr (h _ (mem_extent.mp hs))
  · exact fun h _ hs => mem_extent.mp (h (mem_extent.mpr hs))

/-- Positive generators must discriminate target members from every outsider. -/
private theorem distinguishing_attribute {B : Finset OrthAttribute} {T : Finset TraditionStream}
    {s : TraditionStream} (h : extent B = T) (hs : s ∉ T) :
    ∃ a ∈ B, a ∈ intent T \ row s := by
  have fails : ¬ B ⊆ row s := fun sub => hs (h ▸ mem_extent.mpr sub)
  obtain ⟨a, ha, hout⟩ := Finset.not_subset.mp fails
  have inside : B ⊆ intent T := (intent_extent_galois T B).1 h.ge
  exact ⟨a, ha, Finset.mem_sdiff.mpr ⟨inside ha, hout⟩⟩

private theorem extent_of_generator {B G : Finset OrthAttribute} {T : Finset TraditionStream}
    (lower : G ⊆ B) (upper : B ⊆ intent T) (generates : extent G = T) : extent B = T :=
  Finset.Subset.antisymm (generates ▸ derivations_antitone.2 lower) ((intent_extent_galois T B).2 upper)

def sovereigntyTests : Finset OrthAttribute := {.core .r3, .core .r5, .core .r6}
def covenantTests : Finset OrthAttribute := {.core .r8a, .core .r9}
def respiteTests : Finset OrthAttribute := {.synergisticAgency, .sixEngineRespite}

/-- All descriptions of the ten-stream extent must meet two disjoint sets of
tests. Each of the three sovereign tests works with each of the two covenant
tests. The open-process and Ashari rows witness necessity independently. -/
theorem rational_core_generators_iff (B : Finset OrthAttribute) :
    extent B = rationalCore ↔ B ⊆ intent rationalCore ∧
      (∃ a ∈ B, a ∈ sovereigntyTests) ∧ (∃ b ∈ B, b ∈ covenantTests) := by
  constructor
  · intro h
    have p := distinguishing_attribute h (s := .openProcessChristian) (by decide)
    have q := distinguishing_attribute h (s := .islamicAshariVoluntarist) (by decide)
    rw [show intent rationalCore \ row .openProcessChristian = sovereigntyTests by decide +kernel] at p
    rw [show intent rationalCore \ row .islamicAshariVoluntarist = covenantTests by decide +kernel] at q
    exact ⟨(intent_extent_galois ..).1 h.ge, p, q⟩
  · rintro ⟨upper, ⟨a, ha, hmet⟩, ⟨b, hb, hcov⟩⟩
    have pairs : ∀ i ∈ sovereigntyTests, ∀ j ∈ covenantTests, extent {i, j} = rationalCore := by
      decide +kernel
    exact extent_of_generator (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
      upper (pairs a hmet b hcov)

/-- The Unitarian row agrees on every common Nicene attribute except Hinge 3. -/
theorem nicene_generators_iff (B : Finset OrthAttribute) :
    extent B = classicalNicene ↔ B ⊆ intent classicalNicene ∧ .niceneIncarnation ∈ B := by
  constructor
  · intro h
    obtain ⟨a, ha, hi⟩ := distinguishing_attribute h (s := .unitarianCommissionedAgentChristian)
      (by decide)
    rw [show intent classicalNicene \ row .unitarianCommissionedAgentChristian =
      {.niceneIncarnation} by decide +kernel, Finset.mem_singleton] at hi
    exact ⟨(intent_extent_galois ..).1 h.ge, hi ▸ ha⟩
  · rintro ⟨upper, hn⟩
    exact extent_of_generator (Finset.singleton_subset_iff.mpr hn) upper (by decide +kernel)

/-- All descriptions of the five-stream extent need Hinge 3 and an operational
test. Either agency or the engine conjunction supplies the second observation. -/
theorem nicene_synergist_generators_iff (B : Finset OrthAttribute) :
    extent B = niceneSynergists ↔ B ⊆ intent niceneSynergists ∧
      .niceneIncarnation ∈ B ∧ ∃ a ∈ B, a ∈ respiteTests := by
  constructor
  · intro h
    obtain ⟨a, ha, hi⟩ := distinguishing_attribute h (s := .unitarianCommissionedAgentChristian)
      (by decide)
    rw [show intent niceneSynergists \ row .unitarianCommissionedAgentChristian =
      {.niceneIncarnation} by decide +kernel, Finset.mem_singleton] at hi
    have p := distinguishing_attribute h (s := .augustinianReformedECT) (by decide)
    rw [show intent niceneSynergists \ row .augustinianReformedECT =
      respiteTests by decide +kernel] at p
    exact ⟨(intent_extent_galois ..).1 h.ge, hi ▸ ha, p⟩
  · rintro ⟨upper, hn, a, ha, hr⟩
    have pairs : ∀ i ∈ respiteTests, extent {.niceneIncarnation, i} = niceneSynergists := by
      decide +kernel
    exact extent_of_generator (Finset.insert_subset hn (Finset.singleton_subset_iff.mpr ha))
      upper (pairs a hr)

/-- To isolate ECT positively, its own finality branch is necessary. The
Eastern Orthodox row contains every other attribute that the ECT row carries. -/
theorem ect_generators_iff (B : Finset OrthAttribute) :
    extent B = {.augustinianReformedECT} ↔
      B ⊆ row .augustinianReformedECT ∧ .classicalECT ∈ B := by
  constructor
  · intro h
    have included : TraditionStream.augustinianReformedECT ∈ extent B := h ▸ Finset.mem_singleton_self _
    obtain ⟨a, ha, hi⟩ := distinguishing_attribute h (s := .easternOrthodoxSynergist) (by decide)
    rw [show intent {.augustinianReformedECT} \ row .easternOrthodoxSynergist =
      {.classicalECT} by decide +kernel, Finset.mem_singleton] at hi
    exact ⟨mem_extent.mp included, hi ▸ ha⟩
  · rintro ⟨upper, he⟩
    apply extent_of_generator (Finset.singleton_subset_iff.mpr he) _ (by decide +kernel)
    intro a ha
    exact mem_intent.mpr (by simpa using upper ha)

def MinimumBasis (T : Finset TraditionStream) (G : Finset OrthAttribute) (k : ℕ) : Prop :=
  extent G = T ∧ G.card = k ∧ ∀ B, extent B = T → k ≤ B.card

private theorem two_attributes_cost_two {B : Finset OrthAttribute} {a b : OrthAttribute}
    (ha : a ∈ B) (hb : b ∈ B) (distinct : a ≠ b) : 2 ≤ B.card := by
  have h : ({a, b} : Finset OrthAttribute) ⊆ B :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  simpa [distinct] using Finset.card_le_card h

theorem exact_minimum_separating_bases :
    MinimumBasis classicalNicene {.niceneIncarnation} 1 ∧
    MinimumBasis rationalCore {.core .r6, .core .r8a} 2 ∧
    MinimumBasis niceneSynergists {.niceneIncarnation, .sixEngineRespite} 2 ∧
    MinimumBasis {.augustinianReformedECT} {.classicalECT} 1 := by
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩,
    ⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩
  · intro B h
    exact Finset.card_pos.mpr ⟨_, ((nicene_generators_iff B).mp h).2⟩
  · intro B h
    obtain ⟨_, ⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩ := (rational_core_generators_iff B).mp h
    have disj : Disjoint sovereigntyTests covenantTests := by decide
    exact two_attributes_cost_two ha hb (fun eq => Finset.disjoint_left.mp disj (eq ▸ hx) hy)
  · intro B h
    obtain ⟨_, hn, a, ha, hr⟩ := (nicene_synergist_generators_iff B).mp h
    exact two_attributes_cost_two hn ha (fun eq =>
      (by decide : OrthAttribute.niceneIncarnation ∉ respiteTests) (eq ▸ hr))
  · intro B h
    exact Finset.card_pos.mpr ⟨_, ((ect_generators_iff B).mp h).2⟩

/-- With Nicene membership known, one binary observation recovers the split.
These are all columns whose value on every synergist differs from its ECT value. -/
theorem nicene_one_bit_separation_exact :
    (∀ s ∈ classicalNicene, incidence s .sixEngineRespite = decide (s ≠ .augustinianReformedECT)) ∧
    Finset.univ.filter (fun a => ∀ s ∈ niceneSynergists,
      incidence s a ≠ incidence .augustinianReformedECT a) =
      {.synergisticAgency, .sixEngineRespite, .classicalECT} := by decide +kernel

/-- Extensional coincidences in this context, across attributes with distinct
definitions. The last equivalence is a two-premise implication in both directions. -/
theorem context_implications_exact (s : TraditionStream) :
    incidence s (.core .r8a) = incidence s (.core .r9) ∧
    incidence s .synergisticAgency = incidence s .sixEngineRespite ∧
    (s ∈ rationalCore ↔ incidence s (.core .r8a) = true ∧ incidence s (.core .r6) = true) := by
  cases s <;> decide

@[simp] theorem extent_empty : extent ∅ = Finset.univ := by ext s; simp

theorem extent_insert (a : OrthAttribute) (B : Finset OrthAttribute) :
    extent (insert a B) = extent B ∩ extent {a} := by
  ext s
  simp only [mem_extent, Finset.mem_inter, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact and_comm

/-- Add a column by intersecting it with each previously generated extent. -/
private def intersections : List OrthAttribute → Finset (Finset TraditionStream)
  | [] => {Finset.univ}
  | a :: tail =>
    let previous := intersections tail
    previous ∪ previous.image (fun S => S ∩ extent {a})

private theorem intersections_exact (as : List OrthAttribute) (S : Finset TraditionStream) :
    S ∈ intersections as ↔ ∃ B ⊆ as.toFinset, extent B = S := by
  induction as generalizing S with
  | nil => simp [intersections, eq_comm]
  | cons a tail ih =>
    rw [intersections, Finset.mem_union, List.toFinset_cons]
    constructor
    · rintro (old | new)
      · obtain ⟨B, hb, h⟩ := (ih S).mp old
        exact ⟨B, hb.trans (Finset.subset_insert ..), h⟩
      · obtain ⟨T, ht, rfl⟩ := Finset.mem_image.mp new
        obtain ⟨B, hb, rfl⟩ := (ih T).mp ht
        exact ⟨insert a B, Finset.insert_subset_insert a hb, extent_insert a B⟩
    · rintro ⟨B, hb, rfl⟩
      have sub := Finset.subset_insert_iff.mp hb
      by_cases ha : a ∈ B
      · right
        apply Finset.mem_image.mpr
        refine ⟨extent (B.erase a), (ih _).mpr ⟨_, sub, rfl⟩, ?_⟩
        rw [← extent_insert, Finset.insert_erase ha]
      · exact Or.inl ((ih _).mpr ⟨B, by simpa [Finset.erase_eq_of_notMem ha] using sub, rfl⟩)

def conceptCatalog : Finset (Finset TraditionStream × Finset OrthAttribute) :=
  (intersections columns).image (fun S => (S, intent S))

theorem concept_census_exact :
    conceptCatalog.card = 17 ∧
    (∀ S B, (S, B) ∈ conceptCatalog ↔ extent B = S ∧ intent S = B) ∧
    (Finset.univ.image row).card = 9 ∧ Fintype.card OrthAttribute = 17 := by
  have enumerated (B : Finset OrthAttribute) : extent B ∈ intersections columns :=
    (intersections_exact ..).2 ⟨B, Finset.subset_univ B, rfl⟩
  refine ⟨?_, ?_, by decide +kernel, by decide⟩
  · unfold conceptCatalog
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    decide +kernel
  · intro S B
    constructor
    · intro h
      obtain ⟨T, ht, eq⟩ := Finset.mem_image.mp h
      obtain ⟨C, _, rfl⟩ := (intersections_exact columns T).1 ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨extent_intent_extent C, rfl⟩
    · rintro ⟨rfl, hi⟩
      exact Finset.mem_image.mpr ⟨_, enumerated B, Prod.ext rfl hi⟩

/-- Bit positions follow the source matrix's ordered list of sixteen streams. -/
private def columnBits (a : OrthAttribute) : ℕ :=
  allTraditionStreams.foldr (fun s bits => 2 * bits + (incidence s a).toNat) 0

private theorem columnBits_correct : ∀ s a,
    (columnBits a).testBit (allTraditionStreams.idxOf s) = incidence s a := by decide +kernel

private theorem extent_eq_of_three_bits {a b c u v : OrthAttribute}
    (h : columnBits a &&& columnBits b &&& columnBits c = columnBits u &&& columnBits v) :
    extent {a, b, c} = extent {u, v} := by
  ext s
  have bits := congrArg (fun n : ℕ => n.testBit (allTraditionStreams.idxOf s)) h
  simp only [Nat.testBit_and, columnBits_correct] at bits
  simpa only [mem_extent, Finset.insert_subset_iff, Finset.singleton_subset_iff, row,
    Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, and_assoc]
    using Bool.eq_iff_iff.mp bits

/-- Every triple has a redundant column. Checking intersections of bit sets
avoids enumerating families of streams or descriptions in the powerset. -/
private theorem triple_redundancy :
    ∀ a b c : OrthAttribute, extent {a, b, c} = extent {a, b} ∨
      extent {a, b, c} = extent {a, c} ∨ extent {a, b, c} = extent {b, c} := by
  have reduce : ∀ a b c : OrthAttribute,
      let x := columnBits a
      let y := columnBits b
      let z := columnBits c
      x &&& y &&& z = x &&& y ∨ x &&& y &&& z = x &&& z ∨ x &&& y &&& z = y &&& z := by
    decide +kernel
  intro a b c
  rcases reduce a b c with h | h | h
  · exact Or.inl (extent_eq_of_three_bits h)
  · exact Or.inr (Or.inl (extent_eq_of_three_bits h))
  · exact Or.inr (Or.inr (extent_eq_of_three_bits h))

/-- Breadth two: every conjunction has an equivalent subfamily of at most two
of its own attributes. The rational core witnesses sharpness. -/
theorem sharp_two_attribute_breadth :
    (∀ B : Finset OrthAttribute, ∃ G ⊆ B, G.card ≤ 2 ∧ extent G = extent B) ∧
    (∃ B : Finset OrthAttribute, ∀ G, extent G = extent B → 2 ≤ G.card) := by
  constructor
  · intro B
    induction B using Finset.induction_on with
    | empty => exact ⟨∅, Finset.Subset.rfl, by decide, rfl⟩
    | @insert a B _ ih =>
      obtain ⟨G, hG, hc, he⟩ := ih
      have grows := Finset.insert_subset_insert a hG
      have same : extent (insert a G) = extent (insert a B) := by
        rw [extent_insert, extent_insert a B, he]
      by_cases small : G.card < 2
      · exact ⟨_, grows, (Finset.card_insert_le ..).trans (by omega), same⟩
      · obtain ⟨b, c, _, rfl⟩ := Finset.card_eq_two.mp (show G.card = 2 by omega)
        rcases triple_redundancy a b c with h | h | h
        · exact ⟨{a, b}, (by simp : ({a, b} : Finset OrthAttribute) ⊆ {a, b, c}).trans grows,
            Finset.card_le_two, h.symm.trans same⟩
        · exact ⟨{a, c}, (by simp : ({a, c} : Finset OrthAttribute) ⊆ {a, b, c}).trans grows,
            Finset.card_le_two, h.symm.trans same⟩
        · exact ⟨{b, c}, (Finset.subset_insert ..).trans grows, Finset.card_le_two, h.symm.trans same⟩
  · obtain ⟨he, _, bound⟩ := exact_minimum_separating_bases.2.1
    exact ⟨_, fun G h => bound G (h.trans he)⟩

/-- Two concrete Nicene rows agree on the entire joint profile. No readout of
that profile can recover the original full-core decision. -/
theorem no_respite_readout_from_core_h3 :
    ¬ ∃ test : Finset CoreAttributeRung × Bool → Prop,
      ∀ s, test (coreH3Profile s) ↔ streamPassesFullCore s = true :=
  DDF.Foundations.ModalAndOntology.no_readout_of_fiber_split
    (x := .easternOrthodoxSynergist) (y := .augustinianReformedECT) (by decide) (by decide) (by decide)

/-- A single additional engine observation recovers the full constructive
realization predicate on every row. -/
theorem e6_iff_full_operational_realization (s : TraditionStream) :
    streamEnginePattern s 5 = true ↔ FullCoreStreamRealization s := by
  obtain ⟨_, _, _, _, _, conditions, realizes⟩ := full_ten_rung_and_six_engine_compatible_streams_exact
  rw [← (respite_engine_implications_exact.1 s).2.1]
  exact ⟨fun h => (realizes s h).1, fun h => (conditions s).2.mpr h.1⟩

/-- The converse observation failure uses a different pair. Even the full
operational record, finality branch and ten core bits leave Hinge 3 unresolved. -/
theorem no_h3_readout_from_finality_agency :
    ¬ ∃ test : Finset CoreAttributeRung × FinalityBranch × Agency × StreamOperationalMechanism → Prop,
      ∀ s, test (coreLadder s, finality s, agency s, streamOperationalMechanism s) ↔
        .incarnateSource ∈ christology s :=
  DDF.Foundations.ModalAndOntology.no_readout_of_fiber_split
    (x := .easternOrthodoxSynergist) (y := .unitarianCommissionedAgentChristian)
    (by decide) (by decide) (by decide)

/-- The two independent readout failures coexist with one missing corner of
the Boolean square. These are empirical implications of the finite context. -/
theorem rational_core_joint_cells :
    rationalCore.image (fun s => (decide (.incarnateSource ∈ christology s), streamPassesFullCore s)) =
      {(true, true), (true, false), (false, true)} := by decide +kernel

def orthogonalTraditionsTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.mkPrefixed "XFER.W20OTA." "INHERITED_RUNGS"
      .r6_organismicGoal .r9_ultimateTelos
      ``all_16_stream_rung_masks_realized_on_single_carrier ``inherited_core_realization .shapes
      ["Changing the interpretation of an inherited rung when separating R8a"]
      "Each inherited test agrees exactly with its original single-carrier witness."
      "The grounding and bearer commitments used for R8a." "Nine inherited rungs on sixteen rows."
  , ConstraintTransfer.mkPrefixed "XFER.W20OTA." "ECT_HOUSEHOLD"
      .r8_moralObligation .r9_ultimateTelos
      ``both_grounds_have_models ``augustinian_realism_and_operational_witness .leavesOpen
      ["Inferring a guaranteed escape from nature-grounded covenant justice"]
      "A single household justice rule governs two distinct persons with different outcomes."
      "The dispute over finality and agency persists after core classification."
      "Infinite-dignity federal household and the Augustinian operational profile."
  , ConstraintTransfer.mkPrefixed "XFER.W20OTA." "RESPITE_READOUT"
      .r8_moralObligation .r9_ultimateTelos
      ``DDF.Foundations.ModalAndOntology.no_readout_of_fiber_split
      ``no_respite_readout_from_core_h3 .forbids
      ["Recovering the full operational decision from the revised core and Hinge 3"]
      "Two classical Nicene rows have identical joint observations and opposite outcomes."
      "Readouts with an additional operational observation." "Sixteen comparative profiles."
  , ConstraintTransfer.mkPrefixed "XFER.W20OTA." "ENGINE_PROBE"
      .r6_organismicGoal .r9_ultimateTelos
      ``full_ten_rung_and_six_engine_compatible_streams_exact ``e6_iff_full_operational_realization .prices
      ["Requiring multiple engine observations to recognize the full realization in this catalog"]
      "One E6 observation decides the existence of the imported full operational realization."
      "Different engine correlations on additional profiles." "Sixteen comparative profiles."
  ]

theorem orthogonalTraditionsTransfers_catalog_ok :
    ConstraintTransfer.CatalogOk "XFER.W20OTA." 4 orthogonalTraditionsTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- Joint classification, sharp separation costs, constructive models and the exact concept census. -/
theorem orthogonal_traditions_axis_master :
    (type_of% @inherited_core_realization) ∧
    (type_of% @core_partition_exact) ∧
    (type_of% @classical_nicene_all_ten) ∧
    (type_of% @obstruction_masks_exact) ∧
    (type_of% @justice_fixes_execution) ∧
    (type_of% @augustinian_realism_and_operational_witness) ∧
    (type_of% @nicene_core_strictly_dominates_non_nicene_on_core_plus_h3) ∧
    (type_of% @nicene_finality_agency_exact) ∧
    (type_of% @christology_fibers_exact) ∧
    (type_of% @respite_engine_implications_exact) ∧
    (type_of% @mem_intent) ∧
    (type_of% @mem_extent) ∧
    (type_of% @intent_extent_galois) ∧
    (type_of% @derivations_antitone) ∧
    (type_of% @double_derivation_extensive) ∧
    (type_of% @extent_intent_extent) ∧
    (type_of% @intent_extent_intent) ∧
    (type_of% @implication_iff_closure) ∧
    (type_of% @rational_core_generators_iff) ∧
    (type_of% @nicene_generators_iff) ∧
    (type_of% @nicene_synergist_generators_iff) ∧
    (type_of% @ect_generators_iff) ∧
    (type_of% @exact_minimum_separating_bases) ∧
    (type_of% @nicene_one_bit_separation_exact) ∧
    (type_of% @context_implications_exact) ∧
    (type_of% @extent_empty) ∧
    (type_of% @extent_insert) ∧
    (type_of% @concept_census_exact) ∧
    (type_of% @sharp_two_attribute_breadth) ∧
    (type_of% @no_respite_readout_from_core_h3) ∧
    (type_of% @e6_iff_full_operational_realization) ∧
    (type_of% @no_h3_readout_from_finality_agency) ∧
    (type_of% @rational_core_joint_cells) ∧
    (type_of% @orthogonalTraditionsTransfers_catalog_ok) ∧
    (type_of% CoreAttributeRung.ofNat_ctorIdx) ∧ (type_of% MoralGround.ofNat_ctorIdx) ∧
    (type_of% BearerStanding.ofNat_ctorIdx) ∧ (type_of% CreatorChristology.ofNat_ctorIdx) ∧
    (type_of% FinalityBranch.ofNat_ctorIdx) ∧ (type_of% Agency.ofNat_ctorIdx) :=
  ⟨inherited_core_realization, core_partition_exact, classical_nicene_all_ten,
   obstruction_masks_exact, justice_fixes_execution,
   augustinian_realism_and_operational_witness,
   nicene_core_strictly_dominates_non_nicene_on_core_plus_h3, nicene_finality_agency_exact,
   christology_fibers_exact, respite_engine_implications_exact, @mem_intent, @mem_extent,
   intent_extent_galois, derivations_antitone, double_derivation_extensive,
   extent_intent_extent, intent_extent_intent, implication_iff_closure,
   rational_core_generators_iff, nicene_generators_iff, nicene_synergist_generators_iff,
   ect_generators_iff, exact_minimum_separating_bases, nicene_one_bit_separation_exact,
   context_implications_exact, extent_empty, extent_insert, concept_census_exact,
   sharp_two_attribute_breadth, no_respite_readout_from_core_h3,
   e6_iff_full_operational_realization, no_h3_readout_from_finality_agency,
   rational_core_joint_cells, orthogonalTraditionsTransfers_catalog_ok,
   CoreAttributeRung.ofNat_ctorIdx, MoralGround.ofNat_ctorIdx, BearerStanding.ofNat_ctorIdx,
   CreatorChristology.ofNat_ctorIdx, FinalityBranch.ofNat_ctorIdx, Agency.ofNat_ctorIdx⟩

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Orthogonal traditions axis"
  master := some ``orthogonal_traditions_axis_master
  requireMasterCoversPublic := true
  auditNonVacuous := true
  auditPrivateTheorems := true
  transfers := AuditTransfer.ofList orthogonalTraditionsTransfers
  bridgeIdPrefix := "XFER.W20OTA."
  requireAllFourKinds := true
  requireUniqueTargets := true
  expectedTransferCount := some 4
}

#print axioms orthogonal_traditions_axis_master

end DDF.UnifiedReality.MetaphysicsAndTheology.OrthogonalTraditionsAxis
