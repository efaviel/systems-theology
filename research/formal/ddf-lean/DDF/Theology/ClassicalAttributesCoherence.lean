import DDF.Foundations.ModalAndOntology
import DDF.Reality.GroundAndContingency

/-!
# Classical attributes of a source

A specification is a set of possible outcomes. Accessibility describes which
outcomes are feasible from a world. An agent has a separate repertoire of moves.
This distinction lets a failed lift have two different explanations, depending
on the properties of the stone and the capacities of the lifter.

Moral judgments have both an extension and a ground. Varying a decree or an
outside code tests the extension. Sustaining paths record explanatory priority,
which agreement on judgments alone cannot determine.
-/

namespace DDF.Theology.ClassicalAttributesCoherence

open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Reality.GroundAndContingency
  (GroundingFrame SelfExistentGround GroundingAdequacy Contingent)
open Relation (ReflTransGen TransGen)

variable {W Move Act Entity Stone : Type*}

/-- Failed moves have no outcome. Every successful execution respects feasibility. -/
structure Agency (W Move : Type*) where
  frame : KripkeFrame W
  execute : W → Move → Option W
  sound : ∀ {w m v}, execute w m = some v → frame.access w v

namespace Agency

variable (A : Agency W Move)

def CanActualize (w : W) (P : Set W) : Prop :=
  ∃ m v, A.execute w m = some v ∧ v ∈ P

/-- An accessible witness supplies both satisfiability and feasibility. -/
def OmnipotentAt (w : W) : Prop :=
  ∀ P : Set W, w ∈ A.frame.dia P → A.CanActualize w P

theorem feasible_of_actualizable {w : W} {P : Set W} :
    A.CanActualize w P → w ∈ A.frame.dia P := by
  rintro ⟨_, v, executed, satisfies⟩
  exact ⟨v, A.sound executed, satisfies⟩

/-- Testing singleton specifications recovers the entire feasible successor relation. -/
theorem omnipotentAt_iff (w : W) :
    A.OmnipotentAt w ↔ ∀ v, A.frame.access w v → ∃ m, A.execute w m = some v := by
  constructor
  · intro power v access
    obtain ⟨m, u, ran, member⟩ := power {v} ⟨v, access, Set.mem_singleton v⟩
    exact ⟨m, (Set.mem_singleton_iff.mp member) ▸ ran⟩
  · rintro reaches P ⟨v, access, member⟩
    obtain ⟨m, ran⟩ := reaches v access
    exact ⟨m, v, ran, member⟩

end Agency

/-- Information alternatives determine knowledge for the full language of predicates.
The two directions express completeness for truth and factivity. -/
def OmniscientAt (information : KripkeFrame W) (w : W) : Prop :=
  ∀ P : Set W, w ∈ information.box P ↔ w ∈ P

/-- Completeness distinguishes the actual world from every other alternative.
Factivity rules out an empty information state. -/
theorem omniscientAt_iff (I : KripkeFrame W) (w : W) :
    OmniscientAt I w ↔ ∀ v, I.access w v ↔ v = w := by
  constructor
  · intro knows v
    constructor
    · intro access
      exact (knows {w}).mpr (Set.mem_singleton w) v access
    · intro same
      subst v
      exact (knows {u | I.access w u}).mp (fun _ h => h)
  · intro alternatives P
    exact ⟨fun known => known w ((alternatives w).mpr rfl),
      fun actual v edge => (alternatives v).mp edge ▸ actual⟩

/-- The lifting task preserves the identity and presence of the stone.
The physical premise concerns feasibility and mentions no agent's moves. -/
structure StoneKinds (W Stone : Type*) (frame : KripkeFrame W) where
  present : Stone → Set W
  raised : Stone → Set W
  liftFeasible : ∀ s w, w ∈ present s → w ∈ frame.dia (present s ∩ raised s)

namespace StoneKinds

def AtRest {frame : KripkeFrame W} (S : StoneKinds W Stone frame) (s : Stone) : Set W :=
  S.present s \ S.raised s

variable {A : Agency W Move} (S : StoneKinds W Stone A.frame)

/-- A lift takes the same stone from rest to a raised position in one execution. -/
def CanLift (w : W) (s : Stone) : Prop :=
  w ∈ S.AtRest s ∧ A.CanActualize w (S.present s ∩ S.raised s)

/-- Creation brings a previously absent stone into a state satisfying the specification. -/
def CanCreate (w : W) (s : Stone) (P : Set W) : Prop :=
  w ∉ S.present s ∧ A.CanActualize w (S.present s ∩ P)

def Unliftable (s : Stone) : Set W :=
  {w | w ∈ S.AtRest s ∧ ¬ S.CanLift w s}

theorem canLift_iff_of_omnipotent {w : W} (power : A.OmnipotentAt w) (s : Stone) :
    S.CanLift w s ↔ w ∈ S.AtRest s :=
  ⟨And.left, fun rest => ⟨rest, power _ (S.liftFeasible s w rest.1)⟩⟩

/-- No world satisfies both parts of the paradoxical specification. -/
theorem stoneParadox (s : Stone) :
    {w | A.OmnipotentAt w} ∩ S.Unliftable s = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro w ⟨power, rest, cannot⟩
  exact cannot ((S.canLift_iff_of_omnipotent power s).mpr rest)

/-- Creation is evaluated at its outcome. Power retained at feasible outcomes
excludes even the possibility of creating an unliftable stone of any size. -/
theorem cannot_create_unliftable {w : W}
    (retains : w ∈ A.frame.box {v | A.OmnipotentAt v}) :
    w ∉ A.frame.dia {v | ∃ s, v ∈ S.Unliftable s} ∧
      ¬ A.CanActualize w {v | ∃ s, v ∈ S.Unliftable s} := by
  have impossible : w ∉ A.frame.dia {v | ∃ s, v ∈ S.Unliftable s} := by
    rintro ⟨v, access, s, stone⟩
    have both : v ∈ {u | A.OmnipotentAt u} ∩ S.Unliftable s := ⟨retains v access, stone⟩
    rw [S.stoneParadox s] at both
    exact both
  exact ⟨impossible, fun attempted => impossible (A.feasible_of_actualizable attempted)⟩

theorem cannot_create_unliftable_of_retention {w : W} (s : Stone)
    (retains : w ∈ A.frame.box {v | A.OmnipotentAt v}) :
    ¬ S.CanCreate w s (S.Unliftable s) := by
  rintro ⟨_, m, v, ran, _, unliftable⟩
  exact (S.cannot_create_unliftable retains).2 ⟨m, v, ran, s, unliftable⟩

end StoneKinds

/-- The two inputs to a verdict are independently variable decrees and outside
codes. The will records actual choices. Intrinsic evils are specified separately. -/
structure MoralOrder (W Act : Type*) where
  nature : W → Set Act
  verdict : W → Set Act → Set Act → Set Act
  wills : W → Set Act
  evil : Set Act

namespace MoralOrder

variable (M : MoralOrder W Act)

def Omnibenevolent : Prop := ∀ w, Disjoint (M.wills w) M.evil

def FaithfulWill : Prop := ∀ w, M.wills w ⊆ M.nature w

def FromNature : Prop := ∀ w decree code, M.verdict w decree code = M.nature w

def DecreeSensitive : Prop :=
  ∃ w d₁ d₂ code, M.verdict w d₁ code ≠ M.verdict w d₂ code

def CodeSensitive : Prop :=
  ∃ w decree c₁ c₂, M.verdict w decree c₁ ≠ M.verdict w decree c₂

/-- Two independent interventions and agreement at the empty inputs characterize
dependence on the nature. Invariance alone would allow any constant verdict. -/
theorem fromNature_iff :
    M.FromNature ↔ (∀ w, M.verdict w ∅ ∅ = M.nature w) ∧
      ¬ M.DecreeSensitive ∧ ¬ M.CodeSensitive := by
  constructor
  · intro h
    refine ⟨fun w => h w ∅ ∅, ?_, ?_⟩
    · rintro ⟨w, d₁, d₂, c, differs⟩
      exact differs ((h w d₁ c).trans (h w d₂ c).symm)
    · rintro ⟨w, d, c₁, c₂, differs⟩
      exact differs ((h w d c₁).trans (h w d c₂).symm)
  · rintro ⟨baseline, decrees, codes⟩ w d c
    calc
      M.verdict w d c = M.verdict w ∅ c := by
        by_contra differs
        exact decrees ⟨w, d, ∅, c, differs⟩
      _ = M.verdict w ∅ ∅ := by
        by_contra differs
        exact codes ⟨w, ∅, c, ∅, differs⟩
      _ = M.nature w := baseline w

end MoralOrder

/-- The designated entity supplies the agency, information, and will under study.
A decoded status names its act and records whether that act is approved. -/
structure SourceModel (W Move Act Entity : Type*) where
  agencyOf : Entity → Agency W Move
  informationOf : Entity → KripkeFrame W
  moralsOf : Entity → MoralOrder W Act
  chosen : Entity → W → Option (Move × Act)
  grounding : GroundingFrame W Entity
  source : Entity
  status : Act → Entity
  readStatus : Entity → Option (Act × Bool)

variable (M : SourceModel W Move Act Entity)

abbrev SourceModel.agency := M.agencyOf M.source
abbrev SourceModel.information := M.informationOf M.source
abbrev SourceModel.morals := M.moralsOf M.source

/-- The source selected this act and its associated move ran successfully. -/
def SourceModel.EnactedChoice (w : W) (a : Act) : Prop :=
  ∃ m v, M.chosen M.source w = some (m, a) ∧ M.agency.execute w m = some v

def NecessaryAseity : Prop := SelfExistentGround M.grounding M.source

structure ClassicalAttributes : Prop where
  omnipotence : ∀ w, M.agency.OmnipotentAt w
  omniscience : ∀ w, OmniscientAt M.information w
  omnibenevolence : M.morals.Omnibenevolent
  aseity : NecessaryAseity M
  serial : ∀ w, ∃ v, M.agency.frame.access w v
  faithfulWill : M.morals.FaithfulWill
  actualChoice : ∃ a, a ∈ M.morals.wills M.grounding.actual ∧ M.EnactedChoice M.grounding.actual a

variable {M} in
theorem ClassicalAttributes.canActualize_univ (attrs : ClassicalAttributes M) (w : W) :
    M.agency.CanActualize w Set.univ := by
  obtain ⟨v, feasible⟩ := attrs.serial w
  exact attrs.omnipotence w Set.univ ⟨v, feasible, Set.mem_univ v⟩

/-- The moral nature is stable, has positive content, and excludes intrinsic
evil. Each act has an enduring status that records its classification and
traces to the source through ancestors with unique immediate grounds. -/
structure NatureAccount : Prop where
  stable : ∀ w, M.morals.nature w = M.morals.nature M.grounding.actual
  positive : (M.morals.nature M.grounding.actual).Nonempty
  pure : Disjoint (M.morals.nature M.grounding.actual) M.morals.evil
  expresses : M.morals.FromNature
  origin : ∀ a, TransGen M.grounding.sustains M.source (M.status a)
  uniqueParent : ∀ a {x g h}, ReflTransGen M.grounding.sustains x (M.status a) →
    M.grounding.sustains g x → M.grounding.sustains h x → g = h
  statusExists : ∀ w a, M.grounding.existsAt w (M.status a)
  statusReads : ∀ a, ∃ approved : Bool, M.readStatus (M.status a) = some (a, approved) ∧
    (approved = true ↔ a ∈ M.morals.nature M.grounding.actual)

variable {M} in
/-- Every verdict can be read from the enduring status of the act. -/
theorem NatureAccount.read_status (nature : NatureAccount M) (w : W) (a : Act) (d c : Set Act) :
    ∃ approved : Bool, M.readStatus (M.status a) = some (a, approved) ∧
      (approved = true ↔ a ∈ M.morals.verdict w d c) := by
  rw [nature.expresses w d c, nature.stable w]
  exact nature.statusReads a

variable {M} in
theorem NatureAccount.status_injective (nature : NatureAccount M) : Function.Injective M.status := by
  intro a b same
  obtain ⟨_, readsA, _⟩ := nature.statusReads a
  obtain ⟨_, readsB, _⟩ := nature.statusReads b
  rw [same, readsB] at readsA
  exact (congrArg Prod.fst (Option.some.inj readsA)).symm

theorem enacted_good_choice (attrs : ClassicalAttributes M) (nature : NatureAccount M) :
    ∃ a, M.EnactedChoice M.grounding.actual a ∧ a ∈ M.morals.wills M.grounding.actual ∧
      ∀ d c, a ∈ M.morals.verdict M.grounding.actual d c := by
  obtain ⟨a, willed, enacted⟩ := attrs.actualChoice
  refine ⟨a, enacted, willed, fun d c => ?_⟩
  rw [nature.expresses]
  exact attrs.faithfulWill _ willed

theorem benevolence_of_faithful_will (nature : NatureAccount M)
    (faithful : M.morals.FaithfulWill) : M.morals.Omnibenevolent := by
  intro w
  have pure := nature.pure
  rw [← nature.stable w] at pure
  exact pure.mono_left (faithful w)

/-- Two finite explanations ending at the same fact and beginning at independent
roots have the same root if immediate grounds are unique along the ancestry. -/
theorem independent_ancestors_eq {r : Entity → Entity → Prop} {s g x : Entity}
    (sourceRoot : ∀ y, ¬ r y s) (otherRoot : ∀ y, ¬ r y g)
    (spine : ReflTransGen r s x)
    (parents : ∀ {y p q}, ReflTransGen r y x → r p y → r q y → p = q)
    (other : ReflTransGen r g x) : g = s := by
  induction spine with
  | refl =>
    rcases other.cases_tail with same | ⟨p, _, edge⟩
    · exact same.symm
    · exact (sourceRoot p edge).elim
  | @tail b c _ edge ih =>
    rcases other.cases_tail with same | ⟨p, earlier, last⟩
    · subst c
      exact (otherRoot b edge).elim
    · have same : p = b := parents .refl last edge
      subst p
      exact ih (fun chain => parents (chain.tail edge)) earlier

/-- Derivative standards may mediate a judgment. Only the source can be an
independent ground anywhere in its explanatory ancestry. -/
theorem grounds_of_status (nature : NatureAccount M) (aseity : NecessaryAseity M)
    (a : Act) (g : Entity) :
    ((∀ y, ¬ M.grounding.sustains y g) ∧ TransGen M.grounding.sustains g (M.status a)) ↔
      g = M.source := by
  constructor
  · rintro ⟨root, path⟩
    exact independent_ancestors_eq aseity.2 root (nature.origin a).to_reflTransGen
      (fun chain => nature.uniqueParent a chain) path.to_reflTransGen
  · rintro rfl
    exact ⟨aseity.2, nature.origin a⟩

/-- The identified fact exists at the queried world, gives the verdict there,
and has the designated source as its unique independent ancestor. -/
theorem grounded_status_spec (nature : NatureAccount M) (aseity : NecessaryAseity M)
    (w : W) (a : Act) (d c : Set Act) :
    M.grounding.existsAt w (M.status a) ∧
    (∃ approved : Bool, M.readStatus (M.status a) = some (a, approved) ∧
      (approved = true ↔ a ∈ M.morals.verdict w d c)) ∧
    ∀ g, ((∀ y, ¬ M.grounding.sustains y g) ∧ TransGen M.grounding.sustains g (M.status a)) ↔
      g = M.source :=
  ⟨nature.statusExists w a, nature.read_status w a d c, grounds_of_status M nature aseity a⟩

/-- Under the nature account, changing either input leaves even contingent
choices subject to a fixed good. No independent rival has a sustaining path
to a moral status. The two conclusions concern different kinds of dependence. -/
theorem euthyphroResolution (nature : NatureAccount M) (aseity : NecessaryAseity M) :
    (∀ w d c, M.morals.verdict w d c = M.morals.nature M.grounding.actual) ∧
    (¬ M.morals.DecreeSensitive ∧ ¬ M.morals.CodeSensitive) ∧
    (∀ a g, ((∀ y, ¬ M.grounding.sustains y g) ∧ TransGen M.grounding.sustains g (M.status a)) ↔
      g = M.source) ∧
    (∀ w d c, Disjoint (M.morals.verdict w d c) M.morals.evil) ∧
    (∃ a, ∀ w d c, a ∈ M.morals.verdict w d c) := by
  have fixed w d c := (nature.expresses w d c).trans (nature.stable w)
  refine ⟨fixed, (M.morals.fromNature_iff.mp nature.expresses).2,
    grounds_of_status M nature aseity, ?_, ?_⟩
  · intro w d c
    rw [fixed]
    exact nature.pure
  · obtain ⟨a, good⟩ := nature.positive
    exact ⟨a, fun w d c => (fixed w d c).symm ▸ good⟩

namespace Witness

/-- An empty quarry or a single stone with natural-number mass and lifting flag. -/
abbrev Scene := Option (ℕ × Bool)

inductive Action
  | mercy | justice | cruelty
  deriving DecidableEq

inductive Being
  | source | standard | status (a : Action) | stone (mass : ℕ)
  deriving DecidableEq

def quarry : KripkeFrame Scene := KripkeFrame.universal Scene

def stones : StoneKinds Scene ℕ quarry where
  present n := {w | ∃ raised : Bool, w = some (n, raised)}
  raised n := {w | w = some (n, true)}
  liftFeasible n _ _ := ⟨some (n, true), trivial, ⟨true, rfl⟩, rfl⟩

def fullPower : Agency Scene Scene where
  frame := quarry
  execute _ target := some target
  sound _ := trivial

def intrinsicGoods : Set Action := {Action.mercy, Action.justice}

def chosenAct (w : Scene) : Action := if w.isSome then .justice else .mercy

def order : MoralOrder Scene Action where
  nature _ := intrinsicGoods
  verdict _ _ _ := intrinsicGoods
  wills w := {chosenAct w}
  evil := {Action.cruelty}

def ontology : GroundingFrame Scene Being where
  actual := some (0, false)
  existsAt w
    | .stone n => w ∈ stones.present n
    | _ => True
  sustains g
    | .source => False
    | .standard | .stone _ => g = .source
    | .status _ => g = .standard

def model : SourceModel Scene Scene Action Being where
  agencyOf
    | .source => fullPower
    | _ => ⟨quarry, fun _ _ => none, by
        intro _ _ _ ran
        cases ran⟩
  informationOf
    | .source => ⟨Eq⟩
    | _ => quarry
  moralsOf
    | .source => order
    | _ => { order with wills := fun _ => ∅ }
  chosen
    | .source, w => some (w.map (fun stone => (stone.1, true)), chosenAct w)
    | _, _ => none
  grounding := ontology
  source := .source
  status := .status
  readStatus
    | .status a => some (a, a != .cruelty)
    | _ => none

theorem natureAccount : NatureAccount model := by
  refine ⟨fun _ => rfl, ⟨.mercy, Or.inl rfl⟩, ?_, fun _ _ _ => rfl, ?_, ?_,
    fun _ _ => trivial, ?_⟩
  · exact Set.disjoint_left.mpr (by
      rintro a (h | h) evil
      all_goals subst a; cases evil)
  · intro a
    have first : ontology.sustains .source .standard := rfl
    exact (TransGen.single first).tail (show ontology.sustains .standard (.status a) from rfl)
  · intro a x g h _ left right
    cases x with
    | source => exact left.elim
    | standard | status _ | stone _ => exact left.trans right.symm
  · intro a
    refine ⟨a != .cruelty, rfl, ?_⟩
    change (a != .cruelty) = true ↔ a ∈ intrinsicGoods
    cases a <;> simp [intrinsicGoods]

theorem jointAttributes : ClassicalAttributes model := by
  have faithful : model.morals.FaithfulWill := by
    rintro (_ | x) a chosen
    · exact Or.inl chosen
    · exact Or.inr chosen
  refine ⟨?_, ?_, benevolence_of_faithful_will model natureAccount faithful, ?_,
    fun w => ⟨w, trivial⟩, faithful, ?_⟩
  · exact fun w => (fullPower.omnipotentAt_iff w).mpr fun v _ => ⟨v, rfl⟩
  · exact fun w => (omniscientAt_iff model.information w).mpr fun _ => eq_comm
  · exact ⟨fun _ => trivial, fun _ edge => edge⟩
  · exact ⟨.justice, rfl, some (0, true), some (0, true), rfl, rfl⟩

/-- The designated quarry can be emptied or its stone raised. -/
theorem designated_alternatives :
    ∃ u v, model.agency.frame.access model.grounding.actual u ∧
      model.agency.frame.access model.grounding.actual v ∧ u ≠ v :=
  ⟨none, some (0, true), trivial, trivial, by decide⟩

/-- The same ontology explains each contingent entity and transmits existence
back to its sustainer. A stone of mass zero is present at the designated world. -/
theorem contingent_recipient :
    GroundingAdequacy ontology ∧ Contingent ontology (.stone 0) ∧
      ontology.sustains .source (.stone 0) := by
  constructor
  · constructor
    · intro x contingent
      cases x with
      | source =>
        obtain ⟨w, absent⟩ := contingent.2
        exact (absent trivial).elim
      | standard | stone _ => exact ⟨.source, rfl⟩
      | status _ => exact ⟨.standard, rfl⟩
    · intro g x edge w _
      cases x with
      | source => exact edge.elim
      | standard | stone _ =>
        change g = .source at edge
        subst g
        trivial
      | status _ =>
        change g = .standard at edge
        subst g
        trivial
  · refine ⟨⟨⟨false, rfl⟩, none, ?_⟩, rfl⟩
    rintro ⟨raised, impossible⟩
    cases impossible

/-- Full knowledge of the empty quarry coexists with feasible creation and
lifting at every mass. The accessible alternative can falsify what is known. -/
theorem knows_contingent_and_can_lift :
    none ∈ model.information.box {none} ∧ none ∉ quarry.box {none} ∧
    ∀ n, fullPower.CanActualize none (stones.present n) ∧
      fullPower.CanActualize (some (n, false)) (stones.present n ∩ stones.raised n) := by
  refine ⟨(jointAttributes.omniscience none _).mpr rfl, ?_, ?_⟩
  · intro necessary
    have impossible : some (0, false) = (none : Scene) := necessary _ trivial
    cases impossible
  · intro n
    exact ⟨⟨some (n, false), _, rfl, false, rfl⟩,
      ⟨some (n, true), _, rfl, ⟨true, rfl⟩, rfl⟩⟩

/-- The first execution creates the stone at rest. A second execution lifts it. -/
theorem creates_then_lifts (n : ℕ) :
    stones.CanCreate (A := fullPower) none n {w | stones.CanLift (A := fullPower) w n} := by
  have rest : some (n, false) ∈ stones.AtRest n := ⟨⟨false, rfl⟩, by simp [stones]⟩
  refine ⟨?_, some (n, false), _, rfl, rest.1, rest, ?_⟩
  · rintro ⟨_, impossible⟩
    cases impossible
  · exact (knows_contingent_and_can_lift.2.2 n).2

/-- All attributes hold for one source. Its nature classifies an intrinsic
evil, its good choices vary, and it grounds an actual contingent recipient. -/
theorem jointConsistencyWitness :
    ∃ M : SourceModel Scene Scene Action Being, ClassicalAttributes M ∧ NatureAccount M ∧
      Action.cruelty ∈ M.morals.evil ∧ M.morals.wills none ≠ M.morals.wills (some (0, false)) ∧
      GroundingAdequacy M.grounding ∧ Contingent M.grounding (.stone 0) ∧
      M.grounding.sustains M.source (.stone 0) := by
  refine ⟨model, jointAttributes, natureAccount, rfl, ?_, contingent_recipient⟩
  intro same
  have chosen : Action.mercy ∈ model.morals.wills none := rfl
  rw [same] at chosen
  cases chosen

/-- This maker loses its unrestricted repertoire once a stone exists. A failed
move is the outer `none`. A successful move to the empty quarry is `some none`. -/
def limitedPower : Agency Scene Scene where
  frame := quarry
  execute
    | none, target => some target
    | some _, some (_, true) => none
    | some _, target => some target
  sound _ := trivial

/-- Dropping persistence changes the answer to the creation question. Here the
stone is physically liftable, and the agent really can create it and lose power. -/
theorem power_can_be_lost (n : ℕ) :
    limitedPower.OmnipotentAt none ∧
    limitedPower.CanActualize none ((stones.Unliftable (A := limitedPower)) n) ∧
    ¬ limitedPower.OmnipotentAt (some (n, false)) := by
  let w : Scene := some (n, false)
  have present : w ∈ stones.present n := ⟨false, rfl⟩
  have rest : w ∈ stones.AtRest n := ⟨present, by simp [w, stones]⟩
  have cannot : ¬ limitedPower.CanActualize w (stones.present n ∩ stones.raised n) := by
    rintro ⟨move, v, ran, _, raised⟩
    change v = some (n, true) at raised
    subst v
    rcases move with _ | ⟨k, flag⟩
    · cases ran
    · cases flag <;> cases ran
  exact ⟨(limitedPower.omnipotentAt_iff none).mpr (fun v _ => ⟨v, rfl⟩),
    ⟨w, w, rfl, rest, fun lift => cannot lift.2⟩,
    fun power => cannot (power _ (stones.liftFeasible n w present))⟩

theorem creates_unliftable_when_power_is_lost (n : ℕ) :
    stones.CanCreate (A := limitedPower) none n (stones.Unliftable (A := limitedPower) n) := by
  obtain ⟨m, v, ran, stone⟩ := (power_can_be_lost n).2.1
  refine ⟨?_, m, v, ran, stone.1.1, stone⟩
  rintro ⟨_, impossible⟩
  cases impossible

/-- The two horns can occur independently. A pure decree theory responds only
to decrees. A pure outside-code theory responds only to changes in that code. -/
theorem independent_moral_countermodels :
    let voluntary := { order with verdict := fun _ decree _ => decree }
    let external := { order with verdict := fun _ _ code => code }
    (voluntary.DecreeSensitive ∧ ¬ voluntary.CodeSensitive) ∧
    (external.CodeSensitive ∧ ¬ external.DecreeSensitive) := by
  intro voluntary external
  have differs : ({Action.cruelty} : Set Action) ≠ ∅ := Set.singleton_ne_empty _
  exact ⟨⟨⟨none, _, _, ∅, differs⟩, fun ⟨_, _, _, _, h⟩ => h rfl⟩,
    ⟨⟨none, ∅, _, _, differs⟩, fun ⟨_, _, _, _, h⟩ => h rfl⟩⟩

/-- Deleting the edge from the source to the standard makes the same standard
independent. Every immediate ground of an act's status is preserved. -/
def rival : SourceModel Scene Scene Action Being :=
  { model with grounding := { ontology with
      sustains := fun g x => ontology.sustains g x ∧ x ≠ .standard } }

/-- All four attributes, adequacy for contingent beings, and every moral verdict
survive the deletion. The rival standard now supplies a distinct ultimate ground. -/
theorem agreement_does_not_determine_ground :
    rival.morals = model.morals ∧ rival.morals.FromNature ∧ ClassicalAttributes rival ∧
    GroundingAdequacy rival.grounding ∧
    SelfExistentGround rival.grounding .standard ∧
    TransGen rival.grounding.sustains .standard (rival.status .mercy) ∧
    ¬ NatureAccount rival := by
  have independent : SelfExistentGround rival.grounding .standard :=
    ⟨fun _ => trivial, fun _ incoming => incoming.2 rfl⟩
  have attributes : ClassicalAttributes rival :=
    { jointAttributes with aseity := ⟨fun _ => trivial, fun _ incoming => incoming.1⟩ }
  have adequate : GroundingAdequacy rival.grounding := by
    constructor
    · intro x contingent
      obtain ⟨g, sustains⟩ := contingent_recipient.1.explains x contingent
      refine ⟨g, sustains, ?_⟩
      rintro rfl
      obtain ⟨w, absent⟩ := contingent.2
      exact absent trivial
    · exact fun edge => contingent_recipient.1.supports edge.1
  have edge : rival.grounding.sustains .standard (rival.status .mercy) :=
    ⟨rfl, by decide⟩
  refine ⟨rfl, natureAccount.expresses, attributes, adequate, independent, .single edge, ?_⟩
  intro account
  have impossible := (grounds_of_status rival account attributes.aseity .mercy .standard).mp
    ⟨independent.2, .single edge⟩
  cases impossible

/-- Designating the independent standard tests the standard's own choices. -/
theorem rival_standard_lacks_attributes :
    ¬ ClassicalAttributes { rival with source := .standard } := by
  intro attrs
  obtain ⟨_, _, _, _, selected, _⟩ := attrs.actualChoice
  cases selected

end Witness

end DDF.Theology.ClassicalAttributesCoherence
