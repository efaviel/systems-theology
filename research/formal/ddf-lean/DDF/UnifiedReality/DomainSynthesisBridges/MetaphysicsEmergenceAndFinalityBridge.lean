import DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse
import DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure
import DDF.FrontierDiscovery.InfiniteHorizonMoralAggregationAndRamseyParadoxes
import DDF.FrontierDiscovery.CategoryTheoreticUniversalPropertiesOfUnifiedReality
import DDF.Hinges.CreatorVsCommissionedAgentHinge
import DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge
import DDF.Hinges.EvidentialHorrorAndHiddennessHinge
import DDF.Hinges.FreeRefusalVsRestorativeGraceHinge
import DDF.Reality.LayeredCategories
import DDF.Reality.DisputeResolutionEngine
import DDF.Meta.ModalCollapseMasterTaxonomy
import DDF.Meta.CompleteDisputeDecisionCatalog

/-!
Modal profiles, coarse interventions and infinite lives supply different kinds of
evidence. The dispute engine tests a conclusion against all admissible records.
The records below keep the four philosophical investigations independently
variable. Agreement of reports about a repeated investigation is tested by descent.
-/

namespace DDF.UnifiedReality.DomainSynthesisBridges.MetaphysicsEmergenceAndFinalityBridge

open CategoryTheory CategoryTheory.Limits
open DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse
open DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure
open DDF.FrontierDiscovery.CategoryTheoreticUniversalPropertiesOfUnifiedReality
open DDF.FrontierDiscovery.InfiniteHorizonMoralAggregationAndRamseyParadoxes
open DDF.Meta.ModalCollapseMasterTaxonomy (CreationModel)
open DDF.Reality.LayeredCategories (PhysicalProcess physStates PersonalMoralBearer personToPhysics
  experienceToPhysics personal_fiber_separation)
open DDF.Reality.DisputeResolutionEngine
open DDF.Meta.CompleteDisputeDecisionCatalog

noncomputable section

/-! ### Modal classifications on the same creation model -/

/-- The necessary individual and the contingent individual belong to the same
actual population. This forces inhabited successors and rules out a fixed roster. -/
theorem mixed_creation_taxonomy {W E : Type*} (M : Model W E)
    (mixed : M.GodlikeWithContingentCreation) :
    M.creation.L1 M.actual ∧ M.creation.L2 M.actual ∧ ¬ M.creation.L3 M.actual := by
  obtain ⟨⟨g, common, _⟩, loss⟩ := mixed
  have persistent : M.creation.NecessaryCreature M.actual g :=
    ⟨(common M.actual).1.1, fun v edge => ((common M.actual).2 v edge).1⟩
  have localNec : M.creation.L1 M.actual := ⟨⟨g, persistent⟩, loss⟩
  exact ⟨localNec, CreationModel.l1_implies_l2 _ _ localNec,
    fun fixed => CreationModel.l3_excludes_l1 _ _ fixed localNec⟩

/-- The switch test is exact even after the mixed outcome is strengthened
by three population-level conclusions. Common Godlikeness remains open inside
each inhabited cell, already on two worlds and three possible individuals. -/
structure ModalCell (s : Switches) : Prop where
  consistent : s.Consistent ↔ s.Admissible
  collapse : s.Forces (fun M => M.creation.L4) ↔ s.Admissible ∧ s.rigid = true
  persistence : s.Forces Model.NecessaryCreation ↔ s.Admissible ∧ s.expands = true
  mixed : s.Allows (fun M => M.UniqueNecessaryGodlike ∧ M.creation.L1 M.actual ∧
    M.creation.L2 M.actual ∧ ¬ M.creation.L3 M.actual) ↔ s.Admissible ∧ s.expands = false
  quantifiers : ∀ {W E : Type} (M : Model W E), s.Realized M → ∀ n,
    ((extensionFrame M.toVaryingDomainFrame n).ConverseBarcanValid ↔ s.expands = true) ∧
    ((extensionFrame M.toVaryingDomainFrame n).BarcanValid ↔ s.shrinks = true)
  commonIndividual : s.Admissible →
    Underdetermined (fun M : Model Bool (Fin 3) => s.Realized M) Model.UniqueNecessaryGodlike

theorem modal_cell_classification (s : Switches) : ModalCell s := by
  obtain ⟨consistent, collapse, persistence, mixed, examples⟩ :=
    homl_sixteen_configuration_classification s
  refine ⟨consistent, collapse, persistence, ?_, fun M h n => (h.outcomes n).2.2, ?_⟩
  · constructor
    · rintro ⟨W, E, M, hr, common, localNec, _, _⟩
      exact mixed.mp ⟨W, E, M, hr, common, localNec.2⟩
    · intro bits
      obtain ⟨W, E, M, hr, hm⟩ := mixed.mpr bits
      exact ⟨W, E, M, hr, hm.1, mixed_creation_taxonomy M hm⟩
  · intro ha
    obtain ⟨positive, common, _, negative, noCommon⟩ := examples ha
    exact ⟨⟨_, positive, common⟩, ⟨_, negative, noCommon⟩⟩

/-! ### Causal gain and reconstruction along one observation map -/

/-- Count the lifts of one macro state through the counit of the free lift
and restriction adjunction. A singleton profile isolates the observation map. -/
def counitMultiplicity {n m : ℕ} (c : Graining n m) (a : Fin m) : ℕ :=
  Nat.card {z // ((emergenceProjection c.label).counit.app (fun _ => Unit) a) z = ()}

theorem gain_iff_counit_imbalance {n m : ℕ} [NeZero n] [NeZero m] (c : Graining n m) :
    (∃ T, c.Preserves T ∧ EI T < EI (c.coarse T)) ↔
      ∃ a, counitMultiplicity c a * m ≠ n := by
  have count (a : Fin m) : counitMultiplicity c a = (c.fiber a).card := by
    let e : Site c.label a ≃ ↥(c.fiber a) :=
      ⟨fun x => ⟨x.val, c.mem_fiber.mpr x.property⟩,
       fun x => ⟨x.val, c.mem_fiber.mp x.property⟩, fun _ => rfl, fun _ => rfl⟩
    exact (counit_multiplicity c.label (fun _ => Unit) a ()).trans
      ((Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)))
  simpa only [count] using c.exists_gain_iff

theorem proper_graining_recovery {n m : ℕ} (c : Graining n m) :
    (∃ R, Nonempty (restrict c.label ⋙ R ≅ 𝟭 _)) ∧
    ¬ ∃ R, R.Faithful ∧ Nonempty (restrict c.label ⋙ R ≅ 𝟭 _) := by
  refine ⟨(decoder_iff _).mpr c.onto, ?_⟩
  intro recovery
  have bij := (faithful_decoder_iff _).mp recovery
  have eq := Fintype.card_congr (Equiv.ofBijective _ bij)
  simp only [Fintype.card_fin] at eq
  exact c.smaller.ne eq.symm

/-- Keeping the labels and the conservation law fixed leaves the sign of gain
open. The noisy transition attains positive gain and the identity loses one bit. -/
theorem fixed_partition_gain_open :
    Underdetermined threeToOne.Preserves (fun T => EI T < EI (threeToOne.coarse T)) := by
  refine ⟨⟨micro, micro_preserves, strict_gain⟩, ⟨identityTransition 4, ?_, ?_⟩⟩
  · intro x y mismatch
    have different : y ≠ x := fun eq => mismatch (congrArg threeToOne.label eq)
    simp [identityTransition, different]
  · linarith [identity_loses_one_bit]

/-! ### Overtaking on personal histories -/

open DDF.Hinges.FreeRefusalVsRestorativeGraceHinge

/-- Record a life at a chosen floor until communion, then at the ceiling. -/
def communionStream (f : Utility) (l : Life) : Stream :=
  stream fun t => if l.state t = .communion then 1 else f

/-- A strict floor comparison recovers an absorbing personal outcome at every
proper floor. Persistence turns a single positive observation into reconciliation. -/
theorem communion_overtakes_iff {f : Utility} (proper : f < 1) (l : Life) :
    FloorOvertakes f (communionStream f l) (constant f) ↔ Reconciled l := by
  constructor
  · intro overtakes
    by_contra never
    have absent (t : ℕ) : l.state t ≠ .communion := fun reached =>
      never ⟨t, settled_persists (by decide) reached⟩
    have eq : communionStream f l = constant f := by
      apply BoundedContinuousFunction.ext
      intro t
      change (if l.state t = .communion then (1 : Utility) else f) = f
      simp [absent t]
    rw [eq] at overtakes
    exact (overtaking_floor_possibility f).1 _ overtakes
  · rintro ⟨t, tail⟩
    apply (overtaking_floor_possibility f).2.2.2 _ _ (fun _ => le_rfl)
    constructor
    · intro k
      change f ≤ if l.state k = .communion then (1 : Utility) else f
      split <;> first | exact proper.le | exact le_rfl
    · refine ⟨t, ?_⟩
      change f < if l.state t = .communion then (1 : Utility) else f
      simpa [tail t le_rfl] using proper

/-- A real index respecting every feasible strict overtaking comparison would
also respect every Pareto improvement on the floor. -/
theorem no_anonymous_floor_index {f : Utility} (proper : f < 1) :
    ¬ ∃ W : Stream → ℝ,
      (∀ σ, FinitePermutation σ → ∀ x, MeetsFloor f x → W (reindex x σ) = W x) ∧
      (∀ x y, FloorOvertakes f x y → W y < W x) := by
  rintro ⟨W, anon, ranks⟩
  apply proper.ne
  apply (floor_real_index_iff f).mp
  exact ⟨W, anon, fun x y _ hy h => ranks x y ((overtaking_floor_possibility f).2.2.2 x y hy h)⟩


/-! ### Four disputes with both outcomes witnessed -/

open DDF.Hinges.CreatorVsCommissionedAgentHinge
open DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge
open DDF.Hinges.EvidentialHorrorAndHiddennessHinge
open DDF.Reality.JusticeRedressAndFinality (deniedCare EffectiveRedress)
open DDF.Reality.GoodPrivationAndSuffering

structure CreatorRecord where
  inquiry : Inquiry Unit
  code : CodeLengths
  dossier : Dossier Unit

def CreatorRecord.core (r : CreatorRecord) := SharedEvidence r.inquiry
def CreatorRecord.question (r : CreatorRecord) := UniqueWinner r.inquiry r.code r.dossier H_creator
def CreatorRecord.boundary (r : CreatorRecord) :=
  (2 : ℝ) ^ r.code.extraBits < prerogativeBF r.inquiry r.dossier

theorem creator_exact : ExactHinge CreatorRecord.core CreatorRecord.question CreatorRecord.boundary := by
  apply exactHinge_iff.mpr
  constructor
  · obtain ⟨pos, sharedPos, _, win⟩ :=
      realize_target_odds trialCode .divineIdentity ⟨2, by norm_num⟩
    obtain ⟨neg, sharedNeg, _, lose⟩ :=
      realize_target_odds trialCode .divineIdentity ⟨1 / 2, by norm_num⟩
    refine ⟨⟨⟨pos, trialCode, affirmative {()}⟩, sharedPos,
      (unique_creator_iff ..).mpr (win ▸ by norm_num)⟩, ?_⟩
    refine ⟨⟨neg, trialCode, affirmative {()}⟩, sharedNeg, fun leads => ?_⟩
    have gt := (unique_creator_iff ..).mp leads
    rw [lose] at gt
    norm_num at gt
  · intro r shared
    exact ((unique_creator_iff ..).trans (exact_discriminating_evidence _ _ _ shared)).symm

structure FidelityRecord where
  dialogue : Dialogue Bool Bool Bool
  power : ReturnPower Bool Bool Example.Later Bool Bool Bool Bool

/-- The selected mortal history and injury are fixed. The source has already
issued a pledge to the injured bearer before death. -/
def FidelityRecord.core (r : FidelityRecord) : Prop :=
  ∃ t < 2, r.dialogue.SaidAt t none (some deniedCare.wrong.victim) (.pledge deniedCare.wrong.event)

def FidelityRecord.question (r : FidelityRecord) : Prop :=
  r.power.CanKeepAt r.dialogue none (Example.path .replace) deniedCare 2 4

def FidelityRecord.boundary (r : FidelityRecord) : Prop :=
  ∃ v y parcel, r.dialogue.owner v = none ∧ r.power.canRestore v y parcel ∧
    r.power.returns deniedCare.wrong.victim y ∧ EffectiveRedress Example.verdict deniedCare parcel

theorem fidelity_exact :
    ExactHinge FidelityRecord.core FidelityRecord.question FidelityRecord.boundary := by
  apply exactHinge_iff.mpr
  constructor
  · exact ⟨⟨⟨Example.personal, Example.power⟩, Example.faithful_return.1, Example.faithful_return⟩,
      ⟨⟨Example.personal, { Example.power with canRestore := fun _ _ _ => False }⟩,
        Example.faithful_return.1, Example.promise_without_delivery.2⟩⟩
  · intro r pledge
    have criterion := r.power.can_keep_iff r.dialogue none _ deniedCare
      (k := 4) Example.victim_dies_unhealed
    exact ⟨fun power => criterion.mpr ⟨pledge, by decide, power⟩,
      fun kept => (criterion.mp kept).2.2⟩

structure HorrorRecord where
  episode : HorrorEpisode Bool Unit Unit Unit
  account : DelayAccount Unit

def HorrorRecord.core (r : HorrorRecord) : Prop :=
  2 < r.episode.reviewAt ∧ HorrificInjury r.episode.course r.episode.sufferer r.episode.threshold ∧
    ∀ t ∈ Finset.Ico 0 2, (r.episode.path t).Deprived

def HorrorRecord.question (r : HorrorRecord) : Prop :=
  r.episode.Resolution r.account confidentialityGround 0 2

def HorrorRecord.boundary (r : HorrorRecord) : Prop :=
  let e := r.episode
  e.Permissible ∧ e.course.loss e.sufferer ≤ e.course.review e.sufferer - e.course.acute e.sufferer ∧
    (e.path e.reviewAt).JoyfulEncounter ∧ e.personalGoods.Nonempty ∧
    r.account.reported = Finset.Ico 0 2 ∧
    ∀ t ∈ Finset.Ico 0 2, ∃ g ∈ r.account.cites t, confidentialityGround t g

theorem horror_exact : ExactHinge HorrorRecord.core HorrorRecord.question HorrorRecord.boundary := by
  apply exactHinge_iff.mpr
  constructor
  · let e := delayedEpisode false true 1
    have core (a : DelayAccount Unit) : (HorrorRecord.mk e a).core := by
      refine ⟨(by decide : 2 < 3), ?_, ?_⟩
      · norm_num [e, delayedEpisode, HorrificInjury, CausalMechanism.course,
          WelfareHistory.loss, exposureMechanism]
      · intro t ht
        have early := (Finset.mem_Ico.mp ht).2
        exact ⟨trivial, trivial, by change ¬ 3 ≤ t; omega⟩
    have permit : e.Permissible := (exposure_justified_iff 1 false).mpr rfl
    have defeat : e.InternalDefeat := (delayed_internal_iff ..).mpr ⟨le_rfl, rfl⟩
    refine ⟨⟨⟨e, timingReport true⟩, core _, by
      exact ⟨by decide, by decide, permit, defeat, (timingReport_iff true).mpr rfl⟩⟩,
      ⟨⟨e, timingReport false⟩, core _, fun solved => ?_⟩⟩
    exact Bool.noConfusion ((timingReport_iff false).mp solved.2.2.2.2)
  · intro r h
    exact (r.episode.resolution_iff r.account confidentialityGround (by decide) h.1 h.2.1 h.2.2).symm

/-- Even after moral resolution of a case, a calibrated miss can reverse any
finite lead under multiplicative updating. The same episode works for all leads. -/
theorem resolved_horror_can_reverse_creator_odds :
    ∃ r : HorrorRecord, r.question ∧ 0 < r.episode.course.loss r.episode.sufferer ∧
      0 < hiddenCost r.episode.path 0 2 ∧ ∀ c : CreatorRecord, c.question →
      ∃ (d : DetectionForecast) (hn : (d.underN : ℝ) < 1),
        (d.underN : ℝ) < d.underG ∧ creatorOdds c.inquiry c.code c.dossier * d.noseeumBF hn = 1 / 2 := by
  obtain ⟨e, a, solved, loss, cost, _, _, _, calibrate⟩ :=
    resolution_with_arbitrary_adverse_factor
  refine ⟨⟨e, a⟩, solved, loss, cost, ?_⟩
  intro c win
  let odds := creatorOdds c.inquiry c.code c.dossier
  have lead : 1 < odds := (unique_creator_iff ..).mp win
  have positive : 0 < odds := zero_lt_one.trans lead
  have hq : 0 < 1 / (2 * odds) := by positivity
  have interior : 1 / (2 * odds) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  let q : unitInterval := ⟨_, hq.le, interior.le⟩
  obtain ⟨d, hn, _, adverse, factor, _⟩ := calibrate q hq interior
  refine ⟨d, hn, adverse, ?_⟩
  rw [factor]
  change odds * (1 / (2 * odds)) = 1 / 2
  field_simp

/-- The overtaking question has the same exact boundary as reconciliation.
It does not identify cessation with failure to reconcile. -/
def allLivesOvertake (f : Utility) (w : World Bool) : Prop :=
  ∀ p, FloorOvertakes f (communionStream f (w.life p)) (constant f)

theorem finality_exact {f : Utility} (proper : f < 1) :
    ExactHinge SharedCore (allLivesOvertake f) FiniteResistanceUnderLastingClarity := by
  have eq (w : World Bool) : allLivesOvertake f w ↔ UniversalReconciliation w :=
    forall_congr' fun p => communion_overtakes_iff proper (w.life p)
  have h := exactHinge_iff.mp both_exact_hinges.1
  obtain ⟨⟨yes, hy, home⟩, ⟨no, hn, noHome⟩⟩ := h.1
  exact exactHinge_iff.mpr ⟨⟨⟨yes, hy, (eq yes).mpr home⟩,
    ⟨no, hn, fun allSafe => noHome ((eq no).mp allSafe)⟩⟩,
    fun w hw => (h.2 w hw).trans (eq w).symm⟩

/-! ### Joint semantics of the four investigations -/

inductive Issue
  | creator | fidelity | horror | finality
  deriving DecidableEq

def Evidence : Issue → Type
  | .creator => CreatorRecord
  | .fidelity => FidelityRecord
  | .horror => HorrorRecord
  | .finality => World Bool

def localCore : (i : Issue) → Evidence i → Prop
  | .creator => CreatorRecord.core
  | .fidelity => FidelityRecord.core
  | .horror => HorrorRecord.core
  | .finality => SharedCore

def question : (i : Issue) → Evidence i → Prop
  | .creator => CreatorRecord.question
  | .fidelity => FidelityRecord.question
  | .horror => HorrorRecord.question
  | .finality => UniversalReconciliation

def boundary : (i : Issue) → Evidence i → Prop
  | .creator => CreatorRecord.boundary
  | .fidelity => FidelityRecord.boundary
  | .horror => HorrorRecord.boundary
  | .finality => FiniteResistanceUnderLastingClarity

theorem local_exact (i : Issue) : ExactHinge (localCore i) (question i) (boundary i) := by
  cases i with
  | creator => exact creator_exact
  | fidelity => exact fidelity_exact
  | horror => exact horror_exact
  | finality => exact both_exact_hinges.1

structure FrontierRecord where
  modal : Model Bool (Fin 3)
  channel : Transition 4
  evidence : (i : Issue) → Evidence i

def FrontierRecord.core (s : Switches) (r : FrontierRecord) : Prop :=
  s.Realized r.modal ∧ threeToOne.Preserves r.channel ∧
    (∀ x z, threeToOne.label x = threeToOne.label z → r.channel.row x = r.channel.row z) ∧
    ∀ i, localCore i (r.evidence i)

def outcome (i : Issue) (r : FrontierRecord) : Prop := question i (r.evidence i)
def condition (i : Issue) (r : FrontierRecord) : Prop := boundary i (r.evidence i)

/-- Every assignment is realized over the very same modal witness and the same
stochastic transition within a cell. Only the four investigation records vary. -/
theorem joint_realization (s : Switches) (allowed : s.Admissible) :
    RealizesAll (FrontierRecord.core s) outcome := by
  intro bits
  have realization (i : Issue) : ∃ e, localCore i e ∧ (question i e ↔ bits i = true) := by
    obtain ⟨⟨yes, hy, holds⟩, ⟨no, hn, fails⟩⟩ := (local_exact i).1
    cases hb : bits i with
    | true => exact ⟨yes, hy, iff_of_true holds rfl⟩
    | false => exact ⟨no, hn, iff_of_false fails Bool.false_ne_true⟩
  choose e admissible agrees using realization
  exact ⟨⟨Witness.model s, micro, e⟩,
    ⟨Witness.realizes s allowed, micro_preserves, fun _ _ => micro_constant_on_fibers, admissible⟩,
    agrees⟩

theorem record_exists_iff (s : Switches) : (∃ r, FrontierRecord.core s r) ↔ s.Admissible := by
  refine ⟨fun ⟨_, h⟩ => h.1.admissible, ?_⟩
  intro ha
  obtain ⟨r, hr, _⟩ := joint_realization s ha (fun _ => false)
  exact ⟨r, hr⟩

def fixedAnswers (s : Switches) (i : Issue) (bits : Issue → Bool) (r : FrontierRecord) : Prop :=
  r.core s ∧ ∀ j, j ≠ i → (outcome j r ↔ bits j = true)

/-- The exact hinge survives fixing all three other answers at arbitrary values.
The catalogue supplies both witnesses on that restricted domain. -/
theorem exact_with_other_answers_fixed (s : Switches) (allowed : s.Admissible)
    (i : Issue) (bits : Issue → Bool) :
    ExactHinge (fixedAnswers s i bits) (outcome i) (condition i) := by
  have split := (joint_realization s allowed).underdetermined_fiber i bits
  apply exactHinge_iff.mpr
  exact ⟨split, fun r hr => (exactHinge_iff.mp (local_exact i)).2 _ (hr.1.2.2.2 i)⟩

/-- Hold the raw records of all other investigations fixed as well as the
modal interpretation and transition probabilities. -/
def fixedEvidence (s : Switches) (base : FrontierRecord) (i : Issue) (r : FrontierRecord) : Prop :=
  r.core s ∧ r.modal = base.modal ∧ r.channel = base.channel ∧
    ∀ j, j ≠ i → r.evidence j = base.evidence j

theorem exact_with_other_evidence_fixed {s : Switches} {base : FrontierRecord}
    (valid : base.core s) (i : Issue) :
    ExactHinge (fixedEvidence s base i) (outcome i) (condition i) := by
  let replace (e : Evidence i) : FrontierRecord :=
    { base with evidence := Function.update base.evidence i e }
  have keep (e : Evidence i) (he : localCore i e) : fixedEvidence s base i (replace e) := by
    refine ⟨⟨valid.1, valid.2.1, valid.2.2.1, ?_⟩, rfl, rfl, ?_⟩
    · intro j
      by_cases eq : j = i
      · subst j
        simpa [replace] using he
      · simpa [replace, Function.update_of_ne eq] using valid.2.2.2 j
    · intro j ne
      exact Function.update_of_ne ne _ _
  obtain ⟨⟨yes, hy, pos⟩, ⟨no, hn, neg⟩⟩ := (local_exact i).1
  apply exactHinge_iff.mpr
  refine ⟨⟨⟨replace yes, keep yes hy, ?_⟩, ⟨replace no, keep no hn, ?_⟩⟩,
    fun r hr => (exactHinge_iff.mp (local_exact i)).2 _ (hr.1.2.2.2 i)⟩
  · simpa [outcome, replace] using pos
  · simpa [outcome, replace] using neg

/-- A report can omit an investigation or name it repeatedly. A joint record
exists exactly when its modal cell is inhabited and the pullback of its actual
readings admits a global section. -/
theorem joint_reports_iff_global_section (s : Switches) {I : Type} (name : I → Issue)
    (answers : I → Bool)
    {cone : PullbackCone (observe name (fun _ => Bool)) (datum name (fun _ => Bool) answers)}
    (limit : IsLimit cone) :
    (∃ r, FrontierRecord.core s r ∧ ∀ i, outcome (name i) r ↔ answers i = true) ↔
      s.Admissible ∧ Nonempty (PUnit ⟶ cone.pt) := by
  classical
  let e := modelsOfLimit name (fun _ => Bool) answers limit
  constructor
  · rintro ⟨r, hr, agrees⟩
    have extendsAnswers : Extensions name (fun _ => Bool) answers := by
      refine ⟨fun j => decide (outcome j r), ?_⟩
      funext i
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (agrees i))
    exact ⟨hr.1.admissible, ⟨TypeCat.ofHom fun _ => e.symm extendsAnswers⟩⟩
  · rintro ⟨allowed, ⟨point⟩⟩
    let extension := e (point PUnit.unit)
    obtain ⟨r, hr, agrees⟩ := joint_realization s allowed extension.val
    refine ⟨r, hr, fun i => ?_⟩
    have observed : extension.val (name i) = answers i := congrFun extension.property i
    exact (agrees (name i)).trans (by rw [observed])

/-! ### Consequences shared by every admissible record -/

structure ForcedConsequences (s : Switches) (f : Utility) (r : FrontierRecord) : Prop where
  collapse : r.modal.creation.L4 ↔ s.rigid = true
  quantified : ∀ n,
    ((extensionFrame r.modal.toVaryingDomainFrame n).ConverseBarcanValid ↔ s.expands = true) ∧
    ((extensionFrame r.modal.toVaryingDomainFrame n).BarcanValid ↔ s.shrinks = true)
  gain : EI r.channel < EI (threeToOne.coarse r.channel)
  gap : EI (threeToOne.coarse r.channel) - EI r.channel = 3 / 4 * Real.logb 2 3 - 1
  personalOutcome : ∀ p, FloorOvertakes f (communionStream f ((r.evidence .finality).life p))
    (constant f) ↔ Reconciled ((r.evidence .finality).life p)
  cessation : ConditionalCessation (r.evidence .finality) ↔ PermanentSelfSealing (r.evidence .finality)

theorem forced_across_strata (s : Switches) (allowed : s.Admissible)
    {f : Utility} (proper : f < 1) :
    Verdict.forced.Sound (FrontierRecord.core s) (ForcedConsequences s f) := by
  refine ⟨(record_exists_iff s).mpr allowed, ?_⟩
  intro r hr
  obtain ⟨modal, preserves, rows, evidence⟩ := hr
  have equalGain : EI (threeToOne.coarse r.channel) - EI r.channel =
      EI (threeToOne.coarse micro) - EI micro :=
    ((threeToOne.gain_eq_imbalance_iff preserves).mpr rows).trans
      ((threeToOne.gain_eq_imbalance_iff micro_preserves).mpr
        (fun _ _ => micro_constant_on_fibers)).symm
  exact ⟨(modal.outcomes 0).1, fun n => (modal.outcomes n).2.2,
    sub_pos.mp (equalGain.trans_gt (sub_pos.mpr strict_gain)), equalGain.trans exact_gain,
    fun p => communion_overtakes_iff proper _, conditional_cessation_iff (evidence .finality)⟩

/-- The physical process fibration has cartesian reindexing and free lifts.
The actual repair step still admits no reconstruction of every state profile. -/
structure StratifiedProjectionLaws : Prop where
  fibered : PhysicalExample.processFibration.{0}.totalProjection.IsFibered
  adjoint : ∀ {P Q : PhysicalProcess.{0}} (f : P ⟶ Q),
    Nonempty (liftProfile (physStates.map f) ⊣ PhysicalExample.processFibration.reidx f)
  noDecoder : ∀ R, ¬ Nonempty
    (PhysicalExample.processFibration.reidx PhysicalExample.repairStep ⋙ R ≅ 𝟭 _)
  personalNonreduction : ∀ R : PhysicalProcess.{0} ⥤ PersonalMoralBearer.{0},
    ¬ Nonempty (personToPhysics ⋙ R ≅ 𝟭 _)

theorem stratified_projection_laws : StratifiedProjectionLaws := by
  refine ⟨StratifiedRealityFibration.total_isFibered _,
    fun f => ⟨PhysicalExample.processAdjunction f⟩, PhysicalExample.repair_no_decoder, ?_⟩
  intro R ⟨iso⟩
  exact (personal_fiber_separation.postcompose experienceToPhysics).no_reconstruction R.obj
    (fun A => ⟨(iso.app A).symm⟩)

/-- A single certificate retains the model classes, both sides of every hinge,
the necessary conditions for emergence, and the scope of scalar impossibility. -/
structure FrontierBridge : Prop where
  counts : Fintype.card Switches = 16 ∧ (Finset.univ.filter Switches.Admissible).card = 5
  cells : ∀ s, ModalCell s
  inhabitedCells : ∀ s, (∃ r, FrontierRecord.core s r) ↔ s.Admissible
  forced : ∀ s, s.Admissible → ∀ f, f < 1 →
    Verdict.forced.Sound (FrontierRecord.core s) (ForcedConsequences s f)
  gainCriterion : ∀ {n m : ℕ} [NeZero n] [NeZero m] (c : Graining n m),
    (∃ T, c.Preserves T ∧ EI T < EI (c.coarse T)) ↔ ∃ a, counitMultiplicity c a * m ≠ n
  recovery : ∀ {n m : ℕ} (c : Graining n m), (∃ R, Nonempty (restrict c.label ⋙ R ≅ 𝟭 _)) ∧
    ¬ ∃ R, R.Faithful ∧ Nonempty (restrict c.label ⋙ R ≅ 𝟭 _)
  gainOpen : Underdetermined threeToOne.Preserves (fun T => EI T < EI (threeToOne.coarse T))
  projections : StratifiedProjectionLaws
  noWelfare : ¬ ∃ W : Stream → ℝ, StreamAnonymous W ∧ StreamPareto W
  noContinuousOrder : ¬ Nonempty ContinuousSocialOrder
  noFloorIndex : ∀ f : Utility, f < 1 → ¬ ∃ W : Stream → ℝ,
    (∀ σ, FinitePermutation σ → ∀ x, MeetsFloor f x → W (reindex x σ) = W x) ∧
    (∀ x y, FloorOvertakes f x y → W y < W x)
  overtaking : ∀ f : Utility,
    (∀ x, ¬ FloorOvertakes f x x) ∧
    (∀ x y z, FloorOvertakes f x y → FloorOvertakes f y z → FloorOvertakes f x z) ∧
    (∀ x y (σ τ : Equiv.Perm ℕ), FinitePermutation σ → FinitePermutation τ →
      (FloorOvertakes f (reindex x σ) (reindex y τ) ↔ FloorOvertakes f x y)) ∧
    (∀ x y : Stream, MeetsFloor f y → Improves x y → FloorOvertakes f x y)
  floorHinge : ∀ f : Utility, f < 1 →
    ExactHinge SharedCore (allLivesOvertake f) FiniteResistanceUnderLastingClarity
  cessationHinge : ExactHinge (SharedCore (P := Bool)) ConditionalCessation PermanentSelfSealing
  endlessDeliberation : ∃ w : World Bool, SharedCore w ∧ EndlessDeliberation w ∧
    ¬ UniversalReconciliation w ∧ ¬ ConditionalCessation w
  exactHinges : ∀ s, s.Admissible → ∀ i bits,
    ExactHinge (fixedAnswers s i bits) (outcome i) (condition i)
  fixedRecords : ∀ {s base}, FrontierRecord.core s base → ∀ i,
    ExactHinge (fixedEvidence s base i) (outcome i) (condition i)
  jointReports : ∀ s {I : Type} (name : I → Issue) (answers : I → Bool)
    {cone : PullbackCone (observe name (fun _ => Bool)) (datum name (fun _ => Bool) answers)},
    IsLimit cone →
    ((∃ r, FrontierRecord.core s r ∧ ∀ i, outcome (name i) r ↔ answers i = true) ↔
      s.Admissible ∧ Nonempty (PUnit ⟶ cone.pt))
  adverseUpdate : ∃ r : HorrorRecord, r.question ∧ 0 < r.episode.course.loss r.episode.sufferer ∧
    0 < hiddenCost r.episode.path 0 2 ∧ ∀ c : CreatorRecord, c.question →
    ∃ (d : DetectionForecast) (hn : (d.underN : ℝ) < 1),
      (d.underN : ℝ) < d.underG ∧ creatorOdds c.inquiry c.code c.dossier * d.noseeumBF hn = 1 / 2

theorem MetaphysicsEmergenceAndHingesFrontierBridgeTheorem : FrontierBridge where
  counts := ⟨configuration_counts.1, configuration_counts.2.1⟩
  cells := modal_cell_classification
  inhabitedCells := record_exists_iff
  forced := fun s ha _ hf => forced_across_strata s ha hf
  gainCriterion := gain_iff_counit_imbalance
  recovery := proper_graining_recovery
  gainOpen := fixed_partition_gain_open
  projections := stratified_projection_laws
  noWelfare := no_anonymous_pareto_welfare
  noContinuousOrder := no_anonymous_pareto_continuous_order
  noFloorIndex := fun _ => no_anonymous_floor_index
  overtaking := overtaking_floor_possibility
  floorHinge := fun _ => finality_exact
  cessationHinge := both_exact_hinges.2
  endlessDeliberation := ⟨_, oscillating_countermodel 0⟩
  exactHinges := exact_with_other_answers_fixed
  fixedRecords := exact_with_other_evidence_fixed
  jointReports := joint_reports_iff_global_section
  adverseUpdate := resolved_horror_can_reverse_creator_odds

#print axioms MetaphysicsEmergenceAndHingesFrontierBridgeTheorem

end
end DDF.UnifiedReality.DomainSynthesisBridges.MetaphysicsEmergenceAndFinalityBridge
