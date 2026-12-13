import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Reality.GroundAndContingency
import DDF.Reality.JusticeRedressAndFinality
import DDF.Reality.TruthEncounterAndEpistemicLight
import DDF.Reality.WorldviewComparisonEngine
import DDF.Hinges.CreatorVsCommissionedAgentHinge
import DDF.FrontierDiscovery.CovenantalRivalAndArchiveSelectionBounds

/-!
# Christology and Grace

- **Purpose:** Formal models distinguishing incarnate Creator vs. commissioned envoy, sacramental encounter, atonement coordinates, petitionary prayer thresholds, and participatory grace.
- **Claims and Loci Covered:** Chapters 20 to 23 (`c21-one-god`, `c21-son`, `c21-john`, `c22-pascha`, `c23-grace`); Appendix B Claims `T0` to `T2`, `3`, `10`, `11`, `12` to `12B`, `14`, `15A`, `61`, `63`, and `64`.
- **Formal Boundaries:** Finite cases test deductive entailment, shared-evidence cancellation, and selective-archive direction reversals conditional on stated historical forecasts and coding lengths.
- **Connected Hinges and Frontier Modules:** `DDF.Hinges.CreatorVsCommissionedAgentHinge` (including `SignedCodeLengths`, `creatorOdds_eq`, `general_discriminating_evidence`, `copy_rate_threshold`) and `DDF.FrontierDiscovery.CovenantalRivalAndArchiveSelectionBounds` (`covenantal_rival_cancellation_iff`, `selective_archive_likelihood_bounds`, `same_archive_opposite_directions`).
-/

namespace DDF.ChristologyAndGrace

/-! ## The maker and the envoy (c21-one-god, c21-son, c21-john) -/

structure Creation (Being Life Act : Type*) where
  father : Being
  jesus : Being
  life : Being → Life
  work : Act
  divineOrigin : Life → Act → Prop
  personal : Being → Prop
  good : Being → Prop
  created : Being → Prop
  through : Being → Being → Prop
  invokedAsLord : Being → Prop
  savingAllegiance : Being → Prop
  foundsWorld : Being → Prop
  outlastsWorks : Being → Prop

variable {B L A : Type*}

namespace Creation

variable (m : Creation B L A)

/-- Strict monotheism counts divine lives, leaving the number of persons open. -/
def StrictMonotheism := ∃! l, ∃ a, m.divineOrigin l a

/-- A founder acting as maker exercises the Father's own creative work.
    Instrumental mediation alone does not count as founding the world. -/
def UndividedAction :=
  m.divineOrigin (m.life m.father) m.work ∧
  ∀ x, m.foundsWorld x → m.divineOrigin (m.life x) m.work

/-- Here "through" concerns coming into existence. This premise rules out
    being a cause of one's own origin, including as a first intermediary. -/
def NoSelfOrigin := ∀ x, ¬ m.through x x

def Comprehensive (x : B) := ∀ y, m.created y → m.through x y

def UncreatedCreator (x : B) := ¬ m.created x ∧ m.Comprehensive x ∧ m.foundsWorld x

def GeneralTheism :=
  m.personal m.father ∧ m.good m.father ∧ m.divineOrigin (m.life m.father) m.work

def UncreatedPersonalLogos :=
  m.personal m.jesus ∧ m.jesus ≠ m.father ∧ m.UncreatedCreator m.jesus ∧
  m.life m.jesus = m.life m.father ∧ m.savingAllegiance m.jesus

/-- The envoy's own origin is from the Father. Every other creature comes
    through the envoy. This is the restricted reading of "all". -/
def FirstCreatedEnvoy :=
  m.personal m.jesus ∧ m.created m.jesus ∧ m.through m.father m.jesus ∧
  ∀ y, m.created y → y ≠ m.jesus → m.through m.jesus y

/-- The labels track attributed content even in worlds where the underlying
    propositions happen to have the same truth value. -/
inductive Attribution where
  | paulineLordship | hebrewsMaker | johannineWord
  deriving DecidableEq

def Content : Attribution → Prop
  | .paulineLordship => m.invokedAsLord m.jesus ∧ m.savingAllegiance m.jesus
  | .hebrewsMaker => m.foundsWorld m.jesus ∧ m.outlastsWorks m.jesus
  | .johannineWord => m.personal m.jesus ∧ m.jesus ≠ m.father ∧ m.Comprehensive m.jesus

structure CreatorPredicates : Prop where
  paul : m.Content .paulineLordship
  hebrews : m.Content .hebrewsMaker
  john : m.Content .johannineWord

theorem comprehensive_excludes_created (h : m.NoSelfOrigin) {x : B}
    (hall : m.Comprehensive x) : ¬ m.created x :=
  fun hx => h x (hall x hx)

/-- Dropping the created-person restriction would include the personal Logos in His own effects. -/
theorem unrestricted_personal_mediation_impossible (h : m.NoSelfOrigin) (personal : m.personal m.jesus) :
    ¬ ∀ p, m.personal p → m.through m.jesus p :=
  fun all => h m.jesus (all m.jesus personal)

theorem envoy_requires_exception (h : m.NoSelfOrigin) (e : m.FirstCreatedEnvoy) :
    ¬ m.Comprehensive m.jesus ∧ ¬ m.UncreatedCreator m.jesus :=
  ⟨fun hall => m.comprehensive_excludes_created h hall e.2.1, fun hc => hc.1 e.2.1⟩

theorem creator_identification (mono : m.StrictMonotheism) (act : m.UndividedAction)
    (origin : m.NoSelfOrigin) (texts : m.CreatorPredicates) :
    m.UncreatedPersonalLogos ∧ ¬ m.FirstCreatedEnvoy := by
  obtain ⟨_, _, unique⟩ := mono
  have hs := act.2 m.jesus texts.hebrews.1
  have hu := m.comprehensive_excludes_created origin texts.john.2.2
  exact ⟨⟨texts.john.1, texts.john.2.1, ⟨hu, texts.john.2.2, texts.hebrews.1⟩,
    (unique _ ⟨_, hs⟩).trans (unique _ ⟨_, act.1⟩).symm, texts.paul.2⟩,
    fun e => hu e.2.1⟩

end Creation

open DDF.Reality.GroundAndContingency in
/-- An actual derivative and an external ground for the whole series supply the
grounding premise. Identification transports it across the shared divine life. -/
theorem identified_life_is_ground {World Entity : Type*} (m : Creation B L A)
    (mono : m.StrictMonotheism) (act : m.UndividedAction) (origin : m.NoSelfOrigin)
    (texts : m.CreatorPredicates) (F : GroundingFrame World Entity) (entity : L → Entity)
    (law : GroundingAdequacy F) (whole : ExternalGround F (DerivativeSeries F) (entity (m.life m.father)))
    {x : Entity} (member : x ∈ DerivativeSeries F) (actual : F.existsAt F.actual x) :
    SelfExistentGround F (entity (m.life m.jesus)) ∧ m.jesus ≠ m.father ∧
      ∀ y, m.created y → m.through m.jesus y := by
  obtain ⟨personal, _⟩ := m.creator_identification mono act origin texts
  rw [personal.2.2.2.1]
  exact ⟨whole_series_ground_is_selfExistent F law whole member actual,
    personal.2.1, personal.2.2.1.2.1⟩

/-- Three beings in each interpretation: Father, the proposed Son, and
    another creature. The envoy really mediates the third being's origin. -/
private def reading (envoy : Bool) : Creation (Fin 3) Bool Unit where
  father := 0
  jesus := 1
  life x := decide (x = 0 ∨ (x = 1 ∧ envoy = false))
  work := ()
  divineOrigin l _ := l = true
  personal _ := True
  good _ := True
  created x := x = 2 ∨ (x = 1 ∧ envoy = true)
  through x y := (x ≠ 2 ∧ y = 2) ∨ (x = 0 ∧ y = 1 ∧ envoy = true)
  invokedAsLord x := x = 1
  savingAllegiance x := x = 1
  foundsWorld x := x = 0 ∨ (x = 1 ∧ envoy = false)
  outlastsWorks x := x ≠ 2

private theorem reading_laws (e : Bool) :
    (reading e).StrictMonotheism ∧ (reading e).UndividedAction ∧
    (reading e).NoSelfOrigin ∧ (reading e).GeneralTheism := by
  cases e <;> dsimp [Creation.StrictMonotheism, ExistsUnique, Creation.UndividedAction,
    Creation.NoSelfOrigin, Creation.GeneralTheism, reading] <;> decide

private theorem logos_texts : (reading false).CreatorPredicates := by
  constructor <;> dsimp [Creation.Content, Creation.Comprehensive, reading] <;> decide

theorem logos_and_envoy_witnesses :
    ∃ m n : Creation (Fin 3) Bool Unit,
      (m.StrictMonotheism ∧ m.UndividedAction ∧ m.GeneralTheism ∧
        m.CreatorPredicates ∧ m.UncreatedPersonalLogos ∧ m.created 2) ∧
      (n.StrictMonotheism ∧ n.UndividedAction ∧ n.GeneralTheism ∧
        n.FirstCreatedEnvoy ∧ n.through n.jesus 2 ∧ ¬ n.UncreatedCreator n.jesus) := by
  obtain ⟨mm, ma, mo, mg⟩ := reading_laws false
  obtain ⟨nm, na, no, ng⟩ := reading_laws true
  have he : (reading true).FirstCreatedEnvoy := by
    dsimp [Creation.FirstCreatedEnvoy, reading]
    decide
  exact ⟨reading false, reading true,
    ⟨mm, ma, mg, logos_texts, ((reading false).creator_identification mm ma mo logos_texts).1,
      Or.inl rfl⟩,
    ⟨nm, na, ng, he, Or.inl ⟨by decide, rfl⟩, ((reading true).envoy_requires_exception no he).2⟩⟩

/-- A separately actual Son can keep the full textual predicates and even
    be assigned the same creative work. Two divine lives violate monotheism.
    This tests a different rival from the created envoy. -/
theorem creator_predicates_do_not_count_divine_lives :
    ∃ m : Creation (Fin 3) Bool Unit,
      m.CreatorPredicates ∧ m.NoSelfOrigin ∧ m.UndividedAction ∧
      m.UncreatedCreator m.jesus ∧ m.life m.jesus ≠ m.life m.father ∧ ¬ m.StrictMonotheism := by
  let m : Creation (Fin 3) Bool Unit :=
    { reading false with life := fun x => decide (x = 0), divineOrigin := fun _ _ => True }
  refine ⟨m, ?_, (reading_laws false).2.2.1, ⟨trivial, fun _ _ => trivial⟩, ?_, by decide, ?_⟩
  · exact ⟨logos_texts.paul, logos_texts.hebrews, logos_texts.john⟩
  · exact ⟨(reading false).comprehensive_excludes_created (reading_laws false).2.2.1
      logos_texts.john.2.2, logos_texts.john.2.2, logos_texts.hebrews.1⟩
  · rintro ⟨l, _, unique⟩
    have h : false = true := (unique false ⟨(), trivial⟩).trans (unique true ⟨(), trivial⟩).symm
    contradiction

/-- Both lives originate divine work. The dependence edge runs from the recipient's
life back to its source, independently of the relation of creaturely origination. -/
def Creation.TransmitsDivineLife (m : Creation B L A)
    (dependence : DDF.Foundations.CausalGraphsAndProvenance.RankedDAG L) (source recipient : B) :=
  m.divineOrigin (m.life source) m.work ∧ m.divineOrigin (m.life recipient) m.work ∧
    dependence.edges (m.life recipient) (m.life source)

private def gradedOrder : DDF.Foundations.CausalGraphsAndProvenance.RankedDAG (Fin 3) where
  edges child source := source = 0 ∧ child = 1
  rank x := 2 - x.val
  rank_lt := by rintro _ _ ⟨rfl, rfl⟩; decide

/-- The ordinary creature has its own life. The Son derives divine life from
the Father without being a creature or sharing the Father's numerical life. -/
theorem graded_divine_son_rival :
    ∃ (m : Creation (Fin 3) (Fin 3) Unit)
      (order : DDF.Foundations.CausalGraphsAndProvenance.RankedDAG (Fin 3)),
      m.CreatorPredicates ∧ m.NoSelfOrigin ∧ m.UndividedAction ∧ m.UncreatedCreator m.jesus ∧
      Function.Injective m.life ∧ m.created 2 ∧
      (∀ l, m.divineOrigin l m.work ↔ l = m.life m.father ∨ l = m.life m.jesus) ∧
      ¬ m.divineOrigin (m.life 2) m.work ∧ m.TransmitsDivineLife order m.father m.jesus ∧
      ¬ m.TransmitsDivineLife order m.jesus m.father ∧
      order.rank (m.life m.jesus) < order.rank (m.life m.father) ∧ ¬ m.StrictMonotheism := by
  let m : Creation (Fin 3) (Fin 3) Unit :=
    { reading false with life := id, divineOrigin := fun l _ => l = 0 ∨ l = 1 }
  have texts : m.CreatorPredicates := ⟨logos_texts.paul, logos_texts.hebrews, logos_texts.john⟩
  have origin : m.NoSelfOrigin := (reading_laws false).2.2.1
  have derived : gradedOrder.edges (m.life m.jesus) (m.life m.father) := ⟨rfl, rfl⟩
  refine ⟨m, gradedOrder, texts, origin, ?_,
    ⟨m.comprehensive_excludes_created origin texts.john.2.2, texts.john.2.2, texts.hebrews.1⟩,
    Function.injective_id, Or.inl rfl, fun _ => Iff.rfl, by decide,
    ⟨Or.inl rfl, Or.inr rfl, derived⟩,
    fun reverse => (gradedOrder.rank_lt _ _ derived).asymm (gradedOrder.rank_lt _ _ reverse.2.2),
    gradedOrder.rank_lt_of_path (.single derived), ?_⟩
  · exact ⟨Or.inl rfl, fun _ h => h.imp_right And.left⟩
  · rintro ⟨_, _, unique⟩
    exact (by decide : (0 : Fin 3) ≠ 1)
      ((unique 0 ⟨(), Or.inl rfl⟩).trans (unique 1 ⟨(), Or.inr rfl⟩).symm)

/-! ## A public report, an event and its identity (c21-paul, c21-authorized-identity) -/

inductive BodyState where
  | dead | mortal | incorruptible
  deriving DecidableEq

structure BodilyHistory (Person : Type*) where
  crucifiedDied : Person → ℕ → Prop
  bodilyRaised : Person → ℕ → Prop
  body : Person → ℕ → BodyState

structure EasterHistory (Person Doc : Type*) extends BodilyHistory Person where
  bodilyRaisingReported : Doc → Person → Prop
  handedOn : Doc → Person → Prop

variable {P Doc : Type*}

def ReportTransmitted (h : EasterHistory P Doc) (p : P) :=
  ∃ d, h.bodilyRaisingReported d p ∧ h.handedOn d p

def EventOccurred (h : BodilyHistory P) (p : P) :=
  ∃ d r : ℕ, d < r ∧ h.crucifiedDied p d ∧ h.body p d = .dead ∧
    h.bodilyRaised p r ∧ ∀ u ≥ r, h.body p u = .incorruptible

def TheologicalCreatorIdentity (m : Creation B L A) := m.UncreatedPersonalLogos

/-- The named subject and the beneficiary of the raising may differ. A mortal
revival lasts one epoch before death recurs. Both readings have the same report. -/
private def easterCase [DecidableEq P] (named raised : P) (incorruptible : Bool) :
    EasterHistory P Unit where
  crucifiedDied p t := (p = named ∨ p = raised) ∧ t = 0
  bodilyRaised p t := p = raised ∧ t = 1
  body p t := if p = raised then
      if t = 0 then .dead else if incorruptible then .incorruptible else if t = 1 then .mortal else .dead
    else if p = named then .dead else .mortal
  bodilyRaisingReported _ p := p = named
  handedOn _ p := p = named

private theorem case_report [DecidableEq P] (named raised : P) (b : Bool) :
    ReportTransmitted (easterCase named raised b) named := ⟨(), rfl, rfl⟩

private theorem case_event_iff [DecidableEq P] (named raised p : P) (b : Bool) :
    EventOccurred (easterCase named raised b).toBodilyHistory p ↔ p = raised ∧ b = true := by
  constructor
  · rintro ⟨_, r, _, _, _, ⟨rfl, rfl⟩, lasting⟩
    have atOne := lasting 1 le_rfl
    cases b <;> simp_all [easterCase]
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, 1, by decide, ⟨Or.inr rfl, rfl⟩, by simp [easterCase], ⟨rfl, rfl⟩,
      fun u hu => by simp [easterCase, show u ≠ 0 by omega]⟩

/-- The Word and the subject of proclamation coincide. The other person's
incorruptible raising still supplies no Easter event for the named subject. -/
theorem wrong_bearer_cannot_supply_easter :
    ∃ (h : EasterHistory Bool Unit) (word jesus other : Bool),
      word = jesus ∧ other ≠ jesus ∧ ReportTransmitted h jesus ∧ h.crucifiedDied jesus 0 ∧
      EventOccurred h.toBodilyHistory other ∧ ¬ EventOccurred h.toBodilyHistory jesus :=
  ⟨easterCase false true true, false, false, true, rfl, by decide,
    case_report .., ⟨Or.inl rfl, rfl⟩, (case_event_iff ..).2 ⟨rfl, rfl⟩,
    fun e => Bool.noConfusion ((case_event_iff ..).1 e).1⟩

theorem temporary_revival_is_insufficient :
    ∃ (h : EasterHistory Bool Unit) (p : Bool), ReportTransmitted h p ∧ h.crucifiedDied p 0 ∧
      h.body p 0 = .dead ∧ h.bodilyRaised p 1 ∧ h.body p 1 = .mortal ∧ h.body p 2 = .dead ∧
      ¬ EventOccurred h.toBodilyHistory p :=
  ⟨easterCase true true false, true, case_report .., ⟨Or.inr rfl, rfl⟩, rfl,
    ⟨rfl, rfl⟩, rfl, rfl, fun e => Bool.noConfusion ((case_event_iff ..).1 e).2⟩

/-- Even a readout of all proclamation and handoff entries fails to recover
the event. The revival and resurrection histories have identical entries. -/
theorem easter_truth_unrecoverable_from_reports (p : Bool) :
    let summary := fun h : EasterHistory Bool Unit => (h.bodilyRaisingReported, h.handedOn)
    ¬ ∃ readout, {h | EventOccurred h.toBodilyHistory p} = summary ⁻¹' readout := by
  intro summary decodes
  have same := (DDF.Reality.TruthEncounterAndEpistemicLight.truth_recoverable_iff_constant_on_fibers
    summary {h | EventOccurred h.toBodilyHistory p}).1 decodes
  have revival := (same (easterCase p p true) (easterCase p p false) rfl).1
    ((case_event_iff p p p true).2 ⟨rfl, rfl⟩)
  exact Bool.noConfusion ((case_event_iff p p p false).1 revival).2

theorem resurrection_witness_separation :
    (∃ (h : EasterHistory (Fin 3) Unit) (p : Fin 3),
      ReportTransmitted h p ∧ ¬ EventOccurred h.toBodilyHistory p) ∧
    (∃ (h : EasterHistory (Fin 3) Unit) (m : Creation (Fin 3) Bool Unit),
      ReportTransmitted h m.jesus ∧ EventOccurred h.toBodilyHistory m.jesus ∧
      m.GeneralTheism ∧ m.FirstCreatedEnvoy ∧ ¬ TheologicalCreatorIdentity m) := by
  obtain ⟨_, n, _, _, _, ng, ne, _, nc⟩ := logos_and_envoy_witnesses
  refine ⟨⟨easterCase 1 1 false, 1, case_report ..,
    fun e => Bool.noConfusion ((case_event_iff ..).1 e).2⟩, ?_⟩
  exact ⟨easterCase n.jesus n.jesus true, n, case_report .., (case_event_iff ..).2 ⟨rfl, rfl⟩,
    ng, ne, fun hi => nc hi.2.2.1⟩

def ContentAt (m : Creation B L A) (p : B) (a : Creation.Attribution) :=
  ({m with jesus := p} : Creation B L A).Content a

structure Commission (Person Doc : Type*) where
  missionVindicated : Person → Prop
  commissionRenewed : Person → Prop
  transmits : Doc → Person → Creation.Attribution → Prop
  withinCommission : Person → Creation.Attribution → Prop

/-- A document warrants an attribution only under the local faithfulness
premise for that person's report, event, renewed commission and its scope. -/
def Commission.Faithful (c : Commission B Doc) (h : EasterHistory B Doc) (m : Creation B L A) :=
  ∀ d p a, m.GeneralTheism → ReportTransmitted h p → EventOccurred h.toBodilyHistory p →
    c.missionVindicated p → c.commissionRenewed p → c.transmits d p a →
    c.withinCommission p a → ContentAt m p a

theorem commissioned_identification (h : EasterHistory B Doc) (m : Creation B L A) (word : B)
    (sameSubject : word = m.jesus) (c : Commission B Doc) (faithful : c.Faithful h m)
    (ground : m.GeneralTheism) (proclaimed : ReportTransmitted h m.jesus)
    (event : EventOccurred h.toBodilyHistory m.jesus) (mission : c.missionVindicated m.jesus)
    (renewal : c.commissionRenewed m.jesus) (report : ∀ a, ∃ d, c.transmits d word a)
    (continuity : ∀ a, c.withinCommission m.jesus a)
    (mono : m.StrictMonotheism) (act : m.UndividedAction) (origin : m.NoSelfOrigin) :
    TheologicalCreatorIdentity m ∧ ¬ m.FirstCreatedEnvoy := by
  subst word
  have content (a) : m.Content a := by
    obtain ⟨d, transmits⟩ := report a
    exact faithful d _ a ground proclaimed event mission renewal transmits (continuity a)
  exact m.creator_identification mono act origin ⟨content _, content _, content _⟩

/-- The predicates of the Word do not identify a different historical subject. -/
theorem creator_predicates_require_coreference :
    ∃ (m : Creation (Fin 3) Bool Unit) (word : Fin 3), word ≠ m.jesus ∧
      ({ m with jesus := word } : Creation (Fin 3) Bool Unit).CreatorPredicates ∧
      m.GeneralTheism ∧ ¬ TheologicalCreatorIdentity m := by
  let m := { reading false with jesus := (2 : Fin 3) }
  exact ⟨m, 1, by decide, logos_texts, (reading_laws false).2.2.2,
    fun hi => hi.2.2.1.1 (Or.inl rfl)⟩

private def attestation (scope : Creation.Attribution → Prop) : Commission (Fin 3) Unit where
  missionVindicated := (· = 1)
  commissionRenewed := (· = 1)
  transmits _ p _ := p = 1
  withinCommission p a := p = 1 ∧ scope a

private theorem attestation_faithful (envoy : Bool) (scope : Creation.Attribution → Prop)
    (warrant : ∀ a, scope a → (reading envoy).Content a) (h : EasterHistory (Fin 3) Unit) :
    (attestation scope).Faithful h (reading envoy) := by
  rintro _ _ a _ _ _ _ _ _ ⟨rfl, covered⟩
  exact warrant a covered

/-- Even a real commission can have narrower scope than the later attributions. -/
theorem circulation_does_not_establish_continuity :
    ∃ (h : EasterHistory (Fin 3) Unit) (m : Creation (Fin 3) Bool Unit) (c : Commission (Fin 3) Unit),
      c.Faithful h m ∧ ReportTransmitted h m.jesus ∧ EventOccurred h.toBodilyHistory m.jesus ∧
      m.GeneralTheism ∧ c.missionVindicated m.jesus ∧ c.commissionRenewed m.jesus ∧
      (∀ a, ∃ d, c.transmits d m.jesus a) ∧ c.withinCommission m.jesus .paulineLordship ∧
      ¬ c.withinCommission m.jesus .johannineWord ∧ ¬ TheologicalCreatorIdentity m := by
  let scope := fun a : Creation.Attribution => a = .paulineLordship
  have warrant : ∀ a, scope a → (reading true).Content a := by
    rintro _ rfl
    exact ⟨rfl, rfl⟩
  exact ⟨easterCase 1 1 true, reading true, attestation scope, attestation_faithful true scope warrant _,
    case_report .., (case_event_iff ..).2 ⟨rfl, rfl⟩, (reading_laws true).2.2.2, rfl, rfl,
    fun _ => ⟨(), rfl⟩, ⟨rfl, rfl⟩, fun h => (by decide : ¬ scope .johannineWord) h.2,
    fun hi => hi.2.2.1.1 (Or.inr ⟨rfl, rfl⟩)⟩

/-- One historical subject satisfies all the premises of the positive inference. -/
theorem commissioned_logos_witness :
    ∃ (h : EasterHistory (Fin 3) Unit) (m : Creation (Fin 3) Bool Unit) (c : Commission (Fin 3) Unit),
      c.Faithful h m ∧ ReportTransmitted h m.jesus ∧ EventOccurred h.toBodilyHistory m.jesus ∧
      c.missionVindicated m.jesus ∧ c.commissionRenewed m.jesus ∧
      (∀ a, (∃ d, c.transmits d m.jesus a) ∧ c.withinCommission m.jesus a) ∧
      TheologicalCreatorIdentity m ∧ ¬ m.FirstCreatedEnvoy := by
  let h := easterCase (1 : Fin 3) 1 true
  let c := attestation (fun _ => True)
  have faithful : c.Faithful h (reading false) := by
    apply attestation_faithful
    intro a _
    cases a with
    | paulineLordship => exact logos_texts.paul
    | hebrewsMaker => exact logos_texts.hebrews
    | johannineWord => exact logos_texts.john
  have reported := case_report (1 : Fin 3) 1 true
  have event := (case_event_iff (1 : Fin 3) 1 1 true).2 ⟨rfl, rfl⟩
  obtain ⟨mono, act, origin, ground⟩ := reading_laws false
  exact ⟨h, reading false, c, faithful, reported, event, rfl, rfl,
    fun _ => ⟨⟨(), rfl⟩, rfl, trivial⟩,
    commissioned_identification h (reading false) 1 rfl c faithful ground reported event rfl rfl
      (fun _ => ⟨(), rfl⟩) (fun _ => ⟨rfl, trivial⟩) mono act origin⟩

/-! ## Shared sources (c21-sources, c21-ledger and Appendix B, line 252) -/

section Documents

variable {Doc : Type*} [DecidableEq Doc]

/-- Weights are additive accounting units on identified source routes. -/
def documentWeight (w : Doc → ℕ) (s : Finset Doc) := ∑ d ∈ s, w d

theorem duplicate_weight_exact (w : Doc → ℕ) (s t : Finset Doc) :
    documentWeight w s + documentWeight w t =
    documentWeight w (s ∪ t) + documentWeight w (s ∩ t) :=
  Finset.sum_union_inter.symm

theorem duplicate_weight_strict_iff (w : Doc → ℕ) (s t : Finset Doc) :
    documentWeight w (s ∪ t) < documentWeight w s + documentWeight w t ↔
    ∃ d ∈ s ∩ t, 0 < w d := by
  rw [duplicate_weight_exact, Nat.lt_add_right_iff_pos]
  exact Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)

open DDF.Reality.WorldviewComparisonEngine in
/-- The resurrection and identity registers use common observation keys. The
overlap includes mandatory adverse entries. Re-citing a known key adds no weight. -/
theorem shared_routes_count_once {Domain Outcome : Type*}
    (s t : EvidenceRegister Domain Doc Outcome) (weight : Doc → ℕ) {d : Doc} (known : d ∈ s.sources) :
    documentWeight weight s.sources + documentWeight weight t.sources =
      documentWeight weight (s.sources ∪ t.sources) + documentWeight weight (s.sources ∩ t.sources) ∧
    (documentWeight weight (s.sources ∪ t.sources) <
      documentWeight weight s.sources + documentWeight weight t.sources ↔
      ∃ key ∈ s.sources ∩ t.sources, 0 < weight key) ∧
    documentWeight weight (({s with citations := d :: s.citations}).sources ∪ t.sources) =
      documentWeight weight (s.sources ∪ t.sources) := by
  rw [recitation_preserves_sources s known]
  exact ⟨duplicate_weight_exact .., duplicate_weight_strict_iff .., rfl⟩

/-- Two ledgers each cite two sources and share one positive-weight source.
    If only that shared source is given zero weight, strict inflation vanishes. -/
theorem shared_source_example :
    let s : Finset ℕ := {0, 1}
    let t : Finset ℕ := {1, 2}
    let w := fun d : ℕ => if d = 1 then 0 else 1
    documentWeight (fun _ => 1) s + documentWeight (fun _ => 1) t = 4 ∧
    documentWeight (fun _ => 1) (s ∪ t) = 3 ∧
    documentWeight w s + documentWeight w t = documentWeight w (s ∪ t) ∧
    documentWeight w (s ∪ t) = 2 := by decide

/-- A nonempty roster attached to one transmitted report has one source
    identifier at any roster size, including Paul's open lower bound. -/
theorem one_report_for_a_group {Person : Type*} (roster : Finset Person)
    (nonempty : roster.Nonempty) (d : Doc) :
    roster.image (fun _ => d) = {d} := by
  ext x
  simpa [Finset.mem_image, nonempty.exists_mem] using (eq_comm (a := d) (b := x))

/-- The reported group size in 1 Corinthians 15:6 is a strict lower bound. -/
theorem more_than_five_hundred_is_open :
    ∃ a b : ℕ, 500 < a ∧ 500 < b ∧ a ≠ b :=
  ⟨501, 502, by decide, by decide, by decide⟩

end Documents

open MeasureTheory DDF.Foundations.ProbabilityAndBayesianInference in
/-- Two reports share one observation. Repeating it has unit factor. A further finding
raises the odds exactly when it favors the first account conditional on that shared observation. -/
theorem partially_dependent_report_gain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {H K shared fresh : Set Ω} (hH : MeasurableSet H) (hK : MeasurableSet K)
    (hs : MeasurableSet shared) (hf : MeasurableSet fresh) (left : μ (H ∩ shared) ≠ 0)
    (right : μ (K ∩ shared) ≠ 0) (supported : μ ((K ∩ shared) ∩ fresh) ≠ 0) :
    eventBayesFactor μ (hH.inter hs) (hK.inter hs) hs left right = .positive ⟨1, zero_lt_one⟩ ∧
    ((μ (H ∩ shared)).toReal / (μ (K ∩ shared)).toReal <
      (μ ((H ∩ shared) ∩ fresh)).toReal / (μ ((K ∩ shared) ∩ fresh)).toReal ↔
      1 < finiteEventBayesFactor μ (hH.inter hs) (hK.inter hs) hf left supported) := by
  refine ⟨eventBayesFactor_repeat μ hH hK hs left right, ?_⟩
  rw [joint_odds_eq_mul_eventBayesFactor μ (hH.inter hs) (hK.inter hs) hf left supported]
  exact lt_mul_iff_one_lt_right (div_pos (ENNReal.toReal_pos left (measure_ne_top μ _))
    (ENNReal.toReal_pos right (measure_ne_top μ _)))

/-- Rees's reported 137 of 293. The first division truncates the percentage
    to tenths, and the second rounds to the nearest tenth (half up). -/
theorem rees_sample_percentage :
    (137 * 1000) / 293 = (467 : ℕ) ∧
    (2 * 137 * 1000 + 293) / (2 * 293) = (468 : ℕ) ∧ 2 * 137 < (293 : ℕ) := by
  decide

/-- Seventy of the 363 people were outside the interview sample. These are the sharp
bounds on the population count when their outcomes are unknown. -/
theorem rees_compatible_population_total (total : ℕ) :
    (∃ unobserved ≤ 363 - 293, total = 137 + unobserved) ↔ 137 ≤ total ∧ total ≤ 207 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    omega
  · rintro ⟨lo, hi⟩
    exact ⟨total - 137, by omega, by omega⟩

/-! ## Incarnation, accomplishment and personal application (c22-relations) -/

/-- The five aspects named at c22-assumption, line 9. -/
inductive HumanAspect where
  | body | rationalSoul | understanding | affection | will
  deriving DecidableEq, Repr

theorem complete_assumption_required (assumed healed : HumanAspect → Prop)
    (healingRequiresAssumption : ∀ a, healed a → assumed a) :
    ((∀ a, healed a) → ∀ a, assumed a) ∧
      (¬ assumed .understanding → ¬ ∀ a, healed a) := by
  have whole (h : ∀ a, healed a) (a : HumanAspect) := healingRequiresAssumption a (h a)
  exact ⟨whole, fun missing h => missing (whole h .understanding)⟩

structure Pascha (Person Nature : Type*) where
  head : Person
  nature : Person → Nature
  appointedFor : Person → Prop
  faithfulOffering : Prop
  history : BodilyHistory Person
  spiritJoins : ℕ → Person → Prop
  /-- Participation held by this recipient at the specified epoch. -/
  savingReception : ℕ → Person → Prop
  repudiates : ℕ → Person → Prop
  interruption : ∀ t p, repudiates t p → ¬ savingReception t p

namespace Pascha

variable {P N : Type*} (m : Pascha P N)

def Represents (p : P) := m.nature p = m.nature m.head ∧ m.appointedFor p
def headRaised := EventOccurred m.history m.head
def Accomplished := m.faithfulOffering ∧ m.headRaised

theorem accomplished_of_historical_easter {Doc : Type*} (h : EasterHistory P Doc)
    (creation : Creation P L A) (head : m.head = creation.jesus)
    (history : m.history = h.toBodilyHistory) (offering : m.faithfulOffering)
    (raised : EventOccurred h.toBodilyHistory creation.jesus) : m.Accomplished :=
  ⟨offering, by simpa only [headRaised, history, head] using raised⟩

/-- These concern receivers of an already accomplished act. Effective
    joining can precede articulate consent (c23-capacity). -/
structure Application : Prop where
  effective : ∀ t p, m.Accomplished → m.Represents p → m.spiritJoins t p → m.savingReception t p
  personal : ∀ t p, m.savingReception t p → m.spiritJoins t p

/-- Pointwise application specification lifted to one occasion per recipient. -/
theorem eventual_reception_iff_joining (law : m.Application) (done_ : m.Accomplished)
    (allRepresented : ∀ p, p ≠ m.head → m.Represents p) :
    (∀ p, p ≠ m.head → ∃ t, m.savingReception t p) ↔
    (∀ p, p ≠ m.head → ∃ t, m.spiritJoins t p) := by
  constructor
  · intro all p hp
    obtain ⟨t, ht⟩ := all p hp
    exact ⟨t, law.personal t p ht⟩
  · intro all p hp
    obtain ⟨t, ht⟩ := all p hp
    exact ⟨t, law.effective t p done_ (allRepresented p hp) ht⟩

end Pascha

/-! ## Participation before and after judgment -/

section Participation

variable {Person Nature : Type*} (R : ℕ → Person → Prop)

/-- The first epoch at which this person participates. -/
def FirstAt (p : Person) (t : ℕ) := R t p ∧ ∀ u < t, ¬ R u p

/-- A recorded repudiation interrupts an earlier participation, followed by a later receipt. -/
def ReturnedAfter (D : ℕ → Person → Prop) (p : Person) (k : ℕ) :=
  (∃ u < k, R u p) ∧ D k p ∧ ¬ R k p ∧ ∃ v > k, R v p

def Cofinal (p : Person) := ∀ k, ∃ t ≥ k, R t p

def FinalCommunion (p : Person) := ∃ k, ∀ t ≥ k, R t p

theorem permanent_exclusion_rules_out_universal_final_communion (m : Pascha Person Nature)
    {p : Person} (recipient : p ≠ m.head) {k : ℕ} (excluded : ∀ t ≥ k, ¬ m.savingReception t p) :
    ¬ ∀ q, q ≠ m.head → FinalCommunion m.savingReception q := by
  intro universal
  obtain ⟨j, lasts⟩ := universal p recipient
  exact excluded (max k j) (le_max_left ..) (lasts _ (le_max_right ..))

open DDF.Reality.JusticeRedressAndFinality

/-- The moral history starts at this person's judgment. Alignment constrains only that tail. -/
theorem finalCommunion_iff_eventualReconciliation (p : Person) (j : ℕ) (h : MoralHistory)
    (aligned : ∀ n, h.state n = .communion ↔ R (j + n) p) :
    FinalCommunion R p ↔ EventualReconciliation h := by
  constructor
  · rintro ⟨k, lasts⟩
    exact Filter.eventually_atTop.2 ⟨k, fun n hn => (aligned n).2 (lasts _ (by omega))⟩
  · intro final
    obtain ⟨k, lasts⟩ := Filter.eventually_atTop.1 final
    refine ⟨j + k, fun t ht => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ t by omega)
    exact (aligned n).1 (lasts n (by omega))

/-- Absorption on the judgment clock makes a single postjudgment receipt sufficient.
An earlier receipt need not have this consequence. -/
theorem finalCommunion_iff_postjudgment_receipt (p : Person) (j : ℕ) (h : MoralHistory)
    (aligned : ∀ n, h.state n = .communion ↔ R (j + n) p) :
    FinalCommunion R p ↔ ∃ n, R (j + n) p := by
  constructor
  · rintro ⟨k, lasts⟩
    exact ⟨k, lasts _ (by omega)⟩
  · rintro ⟨n, receipt⟩
    have atEntry := (aligned n).2 receipt
    apply (finalCommunion_iff_eventualReconciliation R p j h aligned).2
    simpa only [EventualReconciliation, atEntry] using
      (settled_state_lasts (h := h) (t := n) (by simp [atEntry]))

theorem finalCommunion_excludes_other_lasting_state (p : Person) (j : ℕ) (h : MoralHistory)
    (aligned : ∀ n, h.state n = .communion ↔ R (j + n) p) (final : FinalCommunion R p)
    {s : PersonalState} (other : s ≠ .communion) : ¬ LastingState h s :=
  fun lasts => other (lasting_state_unique lasts
    ((finalCommunion_iff_eventualReconciliation R p j h aligned).1 final))

/-- Each represented recipient may have a different judgment date and a different entry date.
Application passes the effect of joining to that recipient at each aligned epoch. -/
theorem effective_persuasion_gives_universal_final_communion (m : Pascha Person Nature)
    (law : m.Application) (accomplished : m.Accomplished)
    (represented : ∀ p, p ≠ m.head → m.Represents p) (j : Person → ℕ) (h : Person → MoralHistory)
    (aligned : ∀ p, p ≠ m.head → ∀ n, (h p).state n = .communion ↔ m.spiritJoins (j p + n) p)
    (persuasion : ∀ p, p ≠ m.head → EffectivePersuasion (h p)) :
    ∀ p, p ≠ m.head → FinalCommunion m.savingReception p := by
  intro p hp
  apply (finalCommunion_iff_eventualReconciliation m.savingReception p (j p) (h p) _).2
      (effective_persuasion_reconciles (persuasion p hp))
  intro n
  exact (aligned p hp n).trans ⟨law.effective _ p accomplished (represented p hp), law.personal _ p⟩

private def participationCase (holds refuses : ℕ → Prop) (apart : ∀ t, refuses t → ¬ holds t) :
    Pascha Bool Unit where
  head := false
  nature _ := ()
  appointedFor p := p ≠ false
  faithfulOffering := True
  history := (easterCase false false true).toBodilyHistory
  spiritJoins t _ := holds t
  savingReception t _ := holds t
  repudiates t _ := refuses t
  interruption t _ := apart t

private theorem participationCase_laws (holds refuses apart) :
    let m := participationCase holds refuses apart
    m.Application ∧ m.Accomplished ∧ ∀ p, p ≠ m.head → m.Represents p :=
  ⟨⟨fun _ _ _ _ h => h, fun _ _ h => h⟩, ⟨trivial, (case_event_iff ..).2 ⟨rfl, rfl⟩⟩,
    fun _ hp => ⟨rfl, hp⟩⟩

theorem time_zero_reception_with_permanent_exclusion :
    ∃ m : Pascha Bool Unit, m.head = false ∧ m.Application ∧ m.Accomplished ∧
      (∀ p, p ≠ m.head → m.Represents p) ∧ (∀ p, FirstAt m.savingReception p 0 ∧ m.spiritJoins 0 p) ∧
      m.repudiates 1 true ∧ (∀ p t, 1 ≤ t → ¬ m.savingReception t p) ∧
      ¬ Cofinal m.savingReception true ∧ ¬ (∀ p, p ≠ m.head → FinalCommunion m.savingReception p) := by
  let m := participationCase (· = 0) (· = 1) (by omega)
  obtain ⟨law, done_, represented⟩ := participationCase_laws (· = 0) (· = 1) (by omega)
  have excluded (p : Bool) (t : ℕ) (ht : 1 ≤ t) : ¬ m.savingReception t p := (by omega : t ≠ 0)
  refine ⟨m, rfl, law, done_, represented, fun _ => ⟨⟨rfl, by omega⟩, rfl⟩, rfl, excluded, ?_,
    permanent_exclusion_rules_out_universal_final_communion m (by decide : true ≠ m.head)
      (excluded true)⟩
  intro often
  obtain ⟨t, ht, receipt⟩ := often 1
  exact excluded true t ht receipt

/-- Every repudiation interrupts participation and is followed by a return.
Arbitrarily late interruptions defeat lasting communion even with cofinal reception. -/
theorem alternating_returns_without_final_communion :
    ∃ m : Pascha Bool Unit, m.head = false ∧ m.Application ∧ m.Accomplished ∧
      (∀ p, p ≠ m.head → m.Represents p) ∧ FirstAt m.savingReception true 0 ∧
      (∀ k, ∃ t ≥ k, m.repudiates t true) ∧
      (∀ k, m.repudiates k true → ReturnedAfter m.savingReception m.repudiates true k) ∧
      Cofinal m.savingReception true ∧ ¬ FinalCommunion m.savingReception true := by
  let m := participationCase (fun t => t % 2 = 0) (fun t => t % 2 = 1) (by omega)
  obtain ⟨law, done_, represented⟩ :=
    participationCase_laws (fun t => t % 2 = 0) (fun t => t % 2 = 1) (by omega)
  have interruptions (k : ℕ) : ∃ t ≥ k, m.repudiates t true :=
    ⟨2 * k + 1, by omega, (by omega : (2 * k + 1) % 2 = 1)⟩
  refine ⟨m, rfl, law, done_, represented, ⟨rfl, by omega⟩, interruptions, ?_, ?_, ?_⟩
  · intro k hk
    change k % 2 = 1 at hk
    exact ⟨⟨0, by omega, rfl⟩, hk, m.interruption k true hk, k + 1, by omega,
      (by omega : (k + 1) % 2 = 0)⟩
  · intro k
    exact ⟨2 * k, by omega, (by omega : (2 * k) % 2 = 0)⟩
  · rintro ⟨k, lasts⟩
    obtain ⟨t, ht, declines⟩ := interruptions k
    exact m.interruption t true declines (lasts t ht)

/-- An actual interruption is compatible with lasting return. Epoch one is the
judgment date, so the earlier participation imposes no absorption constraint. -/
theorem lasting_return_after_repudiation :
    ∃ (m : Pascha Bool Unit) (h : MoralHistory), m.head = false ∧ m.Application ∧ m.Accomplished ∧
      (∀ p, p ≠ m.head → m.Represents p) ∧ EffectivePersuasion h ∧
      (∀ n, h.state n = .communion ↔ m.savingReception (1 + n) true) ∧
      FirstAt m.savingReception true 0 ∧ ReturnedAfter m.savingReception m.repudiates true 1 ∧
      FinalCommunion m.savingReception true := by
  obtain ⟨lives, persuaded, _⟩ := universal_restoration_without_common_deadline
  let h := lives 0
  let holds : ℕ → Prop
    | 0 => True
    | n + 1 => h.state n = .communion
  have apart (t : ℕ) (ht : t = 1) : ¬ holds t := by
    subst t
    change h.state 0 ≠ .communion
    simp [h.initiallyExcluded]
  let m := participationCase holds (· = 1) apart
  obtain ⟨law, done_, represented⟩ := participationCase_laws holds (· = 1) apart
  have aligned (p : Bool) (n : ℕ) : h.state n = .communion ↔ m.spiritJoins (1 + n) p := by
    rw [Nat.add_comm]
    rfl
  have final := effective_persuasion_gives_universal_final_communion m law done_ represented
    (fun _ => 1) (fun _ => h) (fun p _ => aligned p) (fun _ _ => persuaded 0) true
    (by decide : true ≠ false)
  obtain ⟨k, lasts⟩ := final
  exact ⟨m, h, rfl, law, done_, represented, persuaded 0, aligned true, ⟨trivial, by omega⟩,
    ⟨⟨0, by decide, trivial⟩, rfl, apart 1 rfl, k + 2, by omega, lasts _ (by omega)⟩, k, lasts⟩

end Participation

/-- Person 0 is the appointed head. Person 1 receives at the beginning.
    The two histories differ only over later joining of person 2. -/
private def paschalHistory (later : Bool) : Pascha (Fin 3) Unit where
  head := 0
  nature _ := ()
  appointedFor p := p ≠ 0
  faithfulOffering := True
  history := (easterCase 0 0 true).toBodilyHistory
  spiritJoins t p := p = 1 ∨ (p = 2 ∧ later = true ∧ 0 < t)
  savingReception t p := p = 1 ∨ (p = 2 ∧ later = true ∧ 0 < t)
  repudiates _ _ := False
  interruption _ _ := False.elim

theorem shared_nature_does_not_settle_reception :
    ∃ early late : Pascha (Fin 3) Unit,
      (∀ m ∈ [early, late], m.Application ∧ m.Accomplished ∧
        (∀ p, m.nature p = m.nature m.head) ∧
        (∀ p, p ≠ m.head → m.Represents p) ∧ m.savingReception 0 1) ∧
      (∀ p, early.savingReception 0 p ↔ late.savingReception 0 p) ∧
      (∃ p, p ≠ early.head ∧ ∀ t, ¬ early.savingReception t p) ∧
      (∀ p, p ≠ late.head → ∃ t, late.savingReception t p) := by
  refine ⟨paschalHistory false, paschalHistory true, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have both (b : Bool) :
        (paschalHistory b).Application ∧ (paschalHistory b).Accomplished ∧
        (∀ p, (paschalHistory b).nature p = (paschalHistory b).nature (paschalHistory b).head) ∧
        (∀ p, p ≠ (paschalHistory b).head → (paschalHistory b).Represents p) ∧
        (paschalHistory b).savingReception 0 1 :=
      ⟨⟨fun _ _ _ _ h => h, fun _ _ h => h⟩, ⟨trivial, (case_event_iff ..).2 ⟨rfl, rfl⟩⟩,
        fun _ => rfl, fun _ hp => ⟨rfl, hp⟩, Or.inl rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> apply both
  · simp [paschalHistory]
  · exact ⟨2, by decide, by simp [paschalHistory]⟩
  · intro p hp
    refine ⟨1, ?_⟩
    change p ≠ 0 at hp
    change p = 1 ∨ (p = 2 ∧ true = true ∧ 0 < (1 : ℕ))
    revert hp p
    decide

/-! ## The objects of grace (c22-judgment, c23-justification, c23-access) -/

/-- The person persists across each change. Historical responsibility and the
    outstanding claim of the injured party have separate coordinates. -/
structure Recipient where
  committedWrong : Bool
  restitutionDue : ℕ
  pardoned : Bool
  righteousStanding : Bool
  renewedPowers : ℕ
  inBody : Bool
  adopted : Bool
  resurrectionPledged : Bool
  deriving DecidableEq, Repr

inductive Gift where
  | forgiveness | forensicJustification | healing | incorporation
  deriving DecidableEq, Repr

/-- Projections of one gift economy. The forensic act includes pardon as at
    c23-justification. Growth is represented by a step in renewed capacity. -/
def Gift.apply : Gift → Recipient → Recipient
  | .forgiveness, s => { s with pardoned := true }
  | .forensicJustification, s => { s with pardoned := true, righteousStanding := true }
  | .healing, s => { s with renewedPowers := s.renewedPowers + 1 }
  | .incorporation, s => { s with inBody := true }

private def beginning : Recipient := ⟨true, 4, false, false, 0, false, false, false⟩

/-- Every pair differs by its effect on the same person before application.
    This tests which object each act changes, without separating the gifts in time. -/
theorem four_distinct_objects : Function.Injective (fun g : Gift => g.apply beginning) := by
  intro g k he
  cases g <;> cases k <;> first | rfl | contradiction

def receiveInChrist (s : Recipient) : Recipient :=
  let r := Gift.incorporation.apply (Gift.healing.apply (Gift.forensicJustification.apply s))
  { r with adopted := true, resurrectionPledged := true }

/-- Specification of one composite gift update, including its one unit of renewed capacity. -/
theorem standing_and_growth (s : Recipient) :
    let r := receiveInChrist s
    r.pardoned = true ∧ r.righteousStanding = true ∧ r.inBody = true ∧
    r.adopted = true ∧ r.resurrectionPledged = true ∧ s.renewedPowers < r.renewedPowers ∧
    r.committedWrong = s.committedWrong ∧ r.restitutionDue = s.restitutionDue :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.lt_succ_self _, rfl, rfl⟩

/-! ## Enacted kingdom (c21-table, c21-wealth, c21-one-god) -/

/-- In the shared meal case, each member's bodily need sets a constraint on
    the allocation. Aggregate provision alone can conceal neglect. -/
def tableServesEach {P : Type*} (needed served : P → ℕ) := ∀ p, needed p ≤ served p

theorem meal_with_enough_food_can_leave_a_member_hungry :
    ∃ (need served shared : Bool → ℕ),
      served false + served true = need false + need true ∧
      served false + served true = shared false + shared true ∧
      ¬ tableServesEach need served ∧ tableServesEach need shared := by
  refine ⟨fun _ => 1, fun p => if p then 2 else 0, fun _ => 1, rfl, rfl, ?_, fun _ => le_rfl⟩
  exact fun h => (by decide : ¬ (1 ≤ (0 : ℕ))) (h false)

/-- Specification of the unpaid fourfold undertaking immediately after receiving the gifts. -/
theorem fourfold_restitution_survives_pardon (loss : ℕ) (positive : 0 < loss) :
    let s := { beginning with restitutionDue := 4 * loss }
    let r := receiveInChrist s
    r.pardoned = true ∧ r.inBody = true ∧ r.restitutionDue = 4 * loss ∧ 0 < r.restitutionDue :=
  ⟨rfl, rfl, rfl, Nat.mul_pos (by decide) positive⟩

namespace Restitution

open DDF.Reality.JusticeRedressAndFinality

/-- A grant addresses a person. A repayment records units actually received on one
identified obligation. Its key carries the claimant, loss, remedy and occurrence. -/
inductive Act (Person Key : Type*) where
  | grant (recipient : Person) (gift : Gift)
  | repay (claim : Key) (units : ℕ)
  deriving DecidableEq

variable {Person Incident Good Choice Remedy : Type*}
local notation "Key" => RemedyClaim Person Incident Good Choice Remedy
variable [DecidableEq Person] [DecidableEq (RemedyClaim Person Incident Good Choice Remedy)]

/-- Read an offender's standing and capacity together with the balance of this claim. -/
def step (c : Key) (s : Recipient) : Act Person Key → Recipient
  | .grant p g => if p = c.wrong.wrong.offender then g.apply s else s
  | .repay target n => if target = c then {s with restitutionDue := s.restitutionDue - n} else s

def run (c : Key) (s : Recipient) (events : List (Act Person Key)) : Recipient :=
  events.foldl (step c) s

def paidTo (c : Key) : Act Person Key → ℕ
  | .grant _ _ => 0
  | .repay target n => if target = c then n else 0

/-- Induction over completed transactions accounts for partial payments and overpayment.
Historical responsibility survives even a payment which settles the full balance. -/
theorem balance_after_history (c : Key) (s : Recipient) (events : List (Act Person Key)) :
    (run c s events).restitutionDue = s.restitutionDue - (events.map (paidTo c)).sum ∧
    (run c s events).committedWrong = s.committedWrong := by
  induction events generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    have one : (step c s e).restitutionDue = s.restitutionDue - paidTo c e ∧
        (step c s e).committedWrong = s.committedWrong := by
      cases e with
      | grant p g => cases g <;> by_cases hp : p = c.wrong.wrong.offender <;> simp [step, paidTo, Gift.apply, hp]
      | repay target n => by_cases hc : target = c <;> simp [step, paidTo, hc]
    obtain ⟨balance, wrong⟩ := ih (step c s e)
    change (run c (step c s e) es).restitutionDue = _ ∧ (run c (step c s e) es).committedWrong = _
    simp only [balance, wrong, one.1, one.2, List.map_cons, List.sum_cons, Nat.sub_sub, and_self]

/-- Over a whole history, a new forensic standing requires an addressed verdict.
Capacity grows once per addressed healing, irrespective of payments and pardons. -/
theorem standing_and_growth_after_history (c : Key) (s : Recipient) (events : List (Act Person Key)) :
    let p := c.wrong.wrong.offender
    ((run c s events).righteousStanding = true ↔
      s.righteousStanding = true ∨ .grant p .forensicJustification ∈ events) ∧
    (run c s events).renewedPowers = s.renewedPowers + events.count (.grant p .healing) := by
  dsimp only
  induction events generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    obtain ⟨verdict, growth⟩ := ih (step c s e)
    simp only [run, List.foldl_cons] at verdict growth ⊢
    rw [verdict, growth, List.count_cons]
    cases e with
    | grant p g =>
      by_cases hp : p = c.wrong.wrong.offender
      · subst p
        cases g <;> simp [step, Gift.apply]
        omega
      · cases g <;> simp [step, hp, Ne.symm hp]
    | repay target n =>
      by_cases hc : target = c <;> simp [step, hc]

/-- The fourfold undertaking is for the victim of this particular loss. Discharge
depends on the sum of receipts credited to this occurrence, in arbitrary order. -/
theorem fourfold_discharge_iff (loss : VictimLoss Person Incident Good Choice) (remedy : Remedy)
    (serial : ℕ) (s : Recipient) (events : List (Act Person Key)) :
    let c : Key := ⟨loss.wrong.victim, loss, remedy, serial⟩
    let start := {s with committedWrong := true, restitutionDue := 4 * loss.required}
    (run c start events).committedWrong = true ∧
      ((run c start events).restitutionDue = 0 ↔ 4 * loss.required ≤ (events.map (paidTo c)).sum) := by
  dsimp only
  obtain ⟨balance, wrong⟩ := balance_after_history _ _ events
  exact ⟨wrong, balance ▸ Nat.sub_eq_zero_iff_le⟩

private def claimForIncident (i : Bool) : RemedyClaim Bool Bool Unit Unit Unit :=
  let loss : VictimLoss Bool Bool Unit Unit := ⟨⟨true, false, i⟩, (), 1, by decide, ()⟩
  ⟨loss.wrong.victim, loss, (), 0⟩

/-- The same offender owes the same victim four units for each of two incidents.
Omitting the payment, or crediting it to the other incident, leaves all four due. -/
theorem pardon_and_payment_on_two_incidents :
    ∃ a b : RemedyClaim Bool Bool Unit Unit Unit,
      a.bearer = b.bearer ∧ a.bearer = a.wrong.wrong.victim ∧ b.bearer = b.wrong.wrong.victim ∧
      a.wrong.wrong.offender = b.wrong.wrong.offender ∧ a.wrong.wrong.event ≠ b.wrong.wrong.event ∧
      let pardon : Act Bool _ := .grant a.wrong.wrong.offender .forgiveness
      let payment : Act Bool _ := .repay a 4
      (run a beginning [pardon]).pardoned = true ∧ (run a beginning [pardon]).restitutionDue = 4 ∧
      (run a beginning [payment]).pardoned = false ∧ (run a beginning [payment]).restitutionDue = 0 ∧
      (run a beginning [pardon, payment]).committedWrong = true ∧
      (run a beginning [pardon, payment]).restitutionDue = 0 ∧
      (run b beginning [pardon, payment]).pardoned = true ∧ (run b beginning [pardon, payment]).restitutionDue = 4 := by
  exact ⟨claimForIncident false, claimForIncident true, by decide⟩

end Restitution

/-! ## The Spirit as agent and the created effects (c23-spirit, c23-discernment) -/

structure SpiritWitness (Bearer Work : Type*) where
  spirit : Bearer
  mood : Bearer
  groupEnergy : Bearer
  creation : Work
  willsGifts : Bearer → Prop
  intercedes : Bearer → Prop
  personal : Bearer → Prop
  perfects : Bearer → Work → Prop
  divine : Bearer → Prop
  feltEffect : Bearer → Prop

namespace SpiritWitness

variable {S W : Type*} (m : SpiritWitness S W)

/-- The readings of intentional action and Basil's undivided creative work
    are separate premises. Neither is inferred from felt effects. -/
structure AgencyReading : Prop where
  pauline : m.willsGifts m.spirit ∧ m.intercedes m.spirit
  basil : m.perfects m.spirit m.creation
  intention : ∀ x, m.willsGifts x → m.personal x
  intrinsicCreation : ∀ x, m.perfects x m.creation → m.divine x
  moodHasNoWill : ¬ m.willsGifts m.mood
  energyDoesNotIntercede : ¬ m.intercedes m.groupEnergy

theorem personal_divine_agent (r : m.AgencyReading) :
    m.personal m.spirit ∧ m.divine m.spirit ∧ m.spirit ≠ m.mood ∧ m.spirit ≠ m.groupEnergy := by
  refine ⟨r.intention _ r.pauline.1, r.intrinsicCreation _ r.basil, ?_, ?_⟩
  · intro he
    exact r.moodHasNoWill (he ▸ r.pauline.1)
  · intro he
    exact r.energyDoesNotIntercede (he ▸ r.pauline.2)

end SpiritWitness

/-- Identical positive observations are compatible with three distinct
    bearers. Only the intentional giver acts in the one creative work. -/
theorem felt_effect_does_not_identify_the_spirit :
    ∃ m : SpiritWitness (Fin 3) Unit, m.AgencyReading ∧
      m.feltEffect m.spirit ∧ m.feltEffect m.mood ∧ m.feltEffect m.groupEnergy ∧
      ¬ m.divine m.mood ∧ ¬ m.personal m.groupEnergy ∧ m.mood ≠ m.groupEnergy := by
  let m : SpiritWitness (Fin 3) Unit := {
    spirit := 0, mood := 1, groupEnergy := 2, creation := (),
    willsGifts := (· = 0), intercedes := (· = 0), personal := (· = 0),
    perfects := fun x _ => x = 0, divine := (· = 0), feltEffect := fun _ => True }
  exact ⟨m, ⟨⟨rfl, rfl⟩, rfl, fun _ h => h, fun _ h => h, by decide, by decide⟩,
    trivial, trivial, trivial, by decide, by decide, by decide⟩

/-! ## Scope checks on the surrounding arguments -/

/-- At c21-literature the apparent burial has a living subject. At c22-death
    the prior execution is part of the narrative warrant for death. -/
theorem burial_needs_evidence_of_death :
    (∃ buried died : Prop, buried ∧ ¬ died) ∧
    (∀ (buried executed died : Prop), (buried ∧ executed) → (executed → died) → died) :=
  ⟨⟨True, False, trivial, id⟩, fun _ _ _ facts lethal => lethal facts.2⟩

/-- The same deadline admits two distinct dates. Ignorance of the precise
    date cannot exclude a generation bound (c21-authorized-identity). -/
theorem deadline_can_leave_the_day_open {first last : ℕ} (window : first < last) :
    ∃ a b : ℕ, a ≠ b ∧ first ≤ a ∧ a ≤ last ∧ first ≤ b ∧ b ≤ last :=
  ⟨first, last, window.ne, le_rfl, window.le, window.le, le_rfl⟩

/-- Keeping the actual date and the missed expectation fixed, moving the upper bound
into the public assertions changes whether every asserted deadline was met. -/
theorem missed_deadline_as_assertion (asserted expected : Finset ℕ) {actual deadline : ℕ}
    (forecast : deadline ∈ expected) (missed : deadline < actual) (sound : ∀ k ∈ asserted, actual ≤ k) :
    deadline ∈ expected \ asserted ∧ ¬ ∀ k ∈ insert deadline asserted, actual ≤ k :=
  ⟨Finset.mem_sdiff.mpr ⟨forecast, fun ha => missed.not_ge (sound _ ha)⟩,
    fun all => missed.not_ge (all _ (Finset.mem_insert_self ..))⟩

/-- Adequacy of the representative answer is a normative premise (c22-objection).
    Agreement about what the head did leaves rival standards of adequacy open. -/
structure JudicialAnswer where
  appointed : Bool
  rendersFidelity : Bool
  bearsJudicialDeath : Bool
  restoresCommunion : Bool
  undergoesTerminalLoss : Bool

def representativeAnswer (a : JudicialAnswer) :=
  a.appointed = true ∧ a.rendersFidelity = true ∧
  a.bearsJudicialDeath = true ∧ a.restoresCommunion = true

theorem representative_and_terminal_standards_diverge :
    ∃ a : JudicialAnswer, representativeAnswer a ∧ a.undergoesTerminalLoss ≠ true ∧
      (∀ adequate : JudicialAnswer → Prop,
        (∀ b, representativeAnswer b → adequate b) →
        ¬ (∀ b, adequate b → b.undergoesTerminalLoss = true)) := by
  let a : JudicialAnswer := ⟨true, true, true, true, false⟩
  have ha : representativeAnswer a := ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨a, ha, by decide, fun _ accepts requires => Bool.noConfusion (requires a (accepts a ha))⟩

/-- Acts 16 is summarized in different orders at c23-opening and c23-communion.
    Possession of both events during one night leaves their order open. -/
theorem same_night_needs_an_order_premise :
    ∃ (wash baptize : Bool → Fin 2),
      wash false < baptize false ∧ baptize true < wash true := by
  exact ⟨fun b => if b then 1 else 0, fun b => if b then 0 else 1, by decide, by decide⟩

/-- If a repudiation is read as permanently excluding all future reception
    for an actual person, universal later reception is impossible. The scope
    of that exclusion is precisely what c23-warnings leaves to Chapter 40. -/
theorem permanent_exclusion_conflicts_with_universal_return {P : Type*}
    (receives : ℕ → P → Prop) (cutoff : ℕ) (p : P)
    (permanent : ∀ t, cutoff ≤ t → ¬ receives t p) :
    ¬ (∀ q, ∃ t, cutoff ≤ t ∧ receives t q) := by
  intro all
  obtain ⟨t, later, accepted⟩ := all p
  exact permanent t later accepted

end DDF.ChristologyAndGrace
