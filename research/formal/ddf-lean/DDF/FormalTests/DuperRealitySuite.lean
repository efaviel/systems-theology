import Duper
import DDF.Reality
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Lean.Util.CollectAxioms

/-!
# Consequence tests across the Reality models

Each bridge specifies which observations, relations, or quantities the two models
share. In particular, a clock on sustaining edges is extra structure. A report of
an incident, an assessment of its author, and a receipt for its victim are three
different observations with different conditions for exact recovery.
-/

namespace DDF.FormalTests.DuperRealitySuite

open DDF.Reality
open scoped BigOperators Topology
noncomputable section

section Clocks
open GroundAndContingency TimeCausationAndPersistence Relation

variable {W S T : Type*} [Preorder T]

/-- Equip the very same sustaining edges with a date in a preordered clock. -/
def sustainingHistory (F : GroundingFrame W S) (date : S → T)
    (advances : ∀ {a b}, F.sustains a b → date a < date b) : CausalHistory S T :=
  ⟨F.sustains, date, advances⟩

/-- Finiteness and the clock supply acyclicity. A contingent point then has
a strictly earlier, necessarily existing source, even for a partial clock. -/
theorem finite_clocked_ground [Finite S] (F : GroundingFrame W S) (date : S → T)
    (advances : ∀ {a b}, F.sustains a b → date a < date b)
    (law : GroundingAdequacy F) {x : S} (dependent : Contingent F x) :
    ∃ g, SelfExistentGround F g ∧ TransGen F.sustains g x ∧ date g < date x := by
  let clock := sustainingHistory F date advances
  have earlier (a b : S) (p : TransGen F.sustains a b) : date a < date b :=
    clock.earlier_of_ancestry p
  have acyclic (a : S) : ¬ TransGen F.sustains a a := fun p => (lt_irrefl _) (earlier a a p)
  obtain ⟨g, root, path⟩ := finite_contingent_reaches_ground F law acyclic dependent
  exact ⟨g, by duper [root, path, earlier g x]⟩

/-- Accessibility of just the dependent point is enough for a ground that
cannot be reached on a return path. The domain may be infinite. -/
theorem accessible_ground_has_no_return (F : GroundingFrame W S)
    (law : GroundingAdequacy F) {x : S} (accessible : Acc F.sustains x)
    (dependent : Contingent F x) :
    ∃ g, SelfExistentGround F g ∧ TransGen F.sustains g x ∧ ¬ TransGen F.sustains x g := by
  have modal := (contingent_iff_universal_contingentAt F x).mp dependent
  obtain ⟨g, root, path⟩ := contingentAt_reaches_ground F _ law accessible modal
  refine ⟨g, root, path, ?_⟩
  intro back
  cases back with
  | single edge => exact root.2 _ edge
  | tail _ edge => exact root.2 _ edge

/-- A clock that advances on sustaining edges strictly dates the ground
before the accessible dependent, including on an infinite frame. -/
theorem accessible_clocked_ground (F : GroundingFrame W S) (date : S → T)
    (advances : ∀ {a b}, F.sustains a b → date a < date b)
    (law : GroundingAdequacy F) {x : S} (accessible : Acc F.sustains x)
    (dependent : Contingent F x) :
    ∃ g, SelfExistentGround F g ∧ TransGen F.sustains g x ∧ date g < date x := by
  obtain ⟨g, root, path, _⟩ := accessible_ground_has_no_return F law accessible dependent
  exact ⟨g, root, path, (sustainingHistory F date advances).earlier_of_ancestry path⟩

/-- The three-level hierarchy realizes indirect dependence without a direct
edge. Its two-step path is visible to the clock functor. -/
theorem hierarchy_has_indirect_clock_arrow :
    ∃ h : CausalHistory (Fin 3) ℕ, h.step = finiteHierarchy.sustains ∧
      Nonempty ((⟨0⟩ : h.Occurrence) ⟶ (⟨2⟩ : h.Occurrence)) ∧
      h.clockFunctor.obj ⟨0⟩ < h.clockFunctor.obj ⟨2⟩ ∧ ¬ h.step 0 2 := by
  let h := sustainingHistory finiteHierarchy Fin.val (fun e => by
    change _ + 1 = _ at e
    omega)
  obtain ⟨_, _, _, _, path, indirect⟩ := finiteHierarchy_grounding
  have arrow : (⟨0⟩ : h.Occurrence) ≤ ⟨2⟩ := path.to_reflTransGen
  have dated : h.clockFunctor.obj ⟨0⟩ < h.clockFunctor.obj ⟨2⟩ := h.earlier_of_ancestry path
  have absent : ¬ h.step 0 2 := indirect
  refine ⟨h, rfl, ⟨CategoryTheory.homOfLE arrow⟩, ?_⟩
  duper [dated, absent]

/-- Even a non-total clock fails on the finite asymmetric three-cycle. -/
theorem cyclic_frame_has_no_clock (date : Fin 3 → T) :
    ¬ ∀ {a b}, cyclicDependence.sustains a b → date a < date b := by
  intro advances
  obtain ⟨law, _, contingent, _, noGround⟩ := finite_asymmetric_cycle_without_ground
  have source := finite_clocked_ground cyclicDependence date advances law (contingent 0)
  duper [source, noGround]

end Clocks

section Reports
open InstitutionsPowerAndAccountability MindModelAndArtificialAgency
open TruthEncounterAndEpistemicLight WorldviewComparisonEngine CategoryTheory

variable {X : Type*}

/-- A personal claim on a complete docket can be routed by the public report
for every owner exactly when every possible issue has some intake channel. -/
theorem docket_claims_iff_coverage (s : ReportingSystem X) :
    (∀ owner : Finset X, ∃ claim : Finset X → Prop,
      ∀ d, claim (s.observed d) ↔ d = owner) ↔ ∀ x, x ∈ s.reportable ∪ s.inspected := by
  rw [← s.observation_injective_iff, ← nonReplaceable_iff_injective]
  apply forall_congr'
  intro owner
  constructor
  · rintro ⟨claim, law⟩ d collision
    duper [law d, law owner, collision]
  · exact (personal_claim_representable_iff s.observed owner).mpr

/-- A single incident can be decoded exactly even if the rest of the docket
is incomplete. The empty docket and the singleton witness necessity. -/
theorem incident_decodable_iff_visible (s : ReportingSystem X) (x : X) :
    (∃ events : Set (Finset X), {d : Finset X | x ∈ d} = s.observed ⁻¹' events) ↔
      x ∈ s.reportable ∪ s.inspected := by
  rw [truth_recoverable_iff_constant_on_fibers]
  change (∀ a b, s.observed a = s.observed b → (x ∈ a ↔ x ∈ b)) ↔ _
  constructor
  · intro fibers
    by_contra hidden
    have collision : s.observed {x} = s.observed ∅ := by
      ext y
      simp only [ReportingSystem.mem_observed, Finset.mem_singleton, Finset.notMem_empty,
        false_and, iff_false]
      rintro ⟨rfl, hx⟩
      exact hidden hx
    duper [fibers {x} ∅ collision, Finset.mem_singleton_self x, Finset.notMem_empty x]
  · intro visible a b equal
    have same : x ∈ s.observed a ↔ x ∈ s.observed b := by rw [equal]
    duper [same, s.mem_observed (x := x) (faults := a),
      s.mem_observed (x := x) (faults := b), visible]

/-- A morphism of observations is a translation valid on *every* docket.
Its direction is determined by inclusion of visible issues in reverse order. -/
theorem report_morphism_iff (s t : ReportingSystem X) :
    Nonempty (observation s.observed ⟶ observation t.observed) ↔
      t.reportable ∪ t.inspected ⊆ s.reportable ∪ s.inspected := by
  rw [observation_morphism_iff]
  constructor
  · rintro ⟨convert, law⟩ x hx
    apply (incident_decodable_iff_visible s x).mp
    refine ⟨{r | x ∈ convert r}, ?_⟩
    ext d
    change x ∈ d ↔ x ∈ convert (s.observed d)
    rw [law]
    duper [t.mem_observed (x := x) (faults := d), hx]
  · intro inclusion
    refine ⟨t.observed, fun d => Finset.ext fun x => ?_⟩
    simp only [ReportingSystem.mem_observed]
    duper [inclusion (a := x)]

/-- Screening an observed docket gives the same survival verdict as screening
the original exactly when every registered falsifier is visible. -/
theorem survival_preserved_iff_falsifiers_visible {C D S O : Type*}
    {R : EvidenceRegister D S O} (A : WorldviewAccount C X R) (s : ReportingSystem X) :
    (∀ d, Survives A (s.observed d) ↔ Survives A d) ↔
      ∀ x ∈ A.falsifiers, x ∈ s.reportable ∪ s.inspected := by
  classical
  constructor
  · intro faithful x decisive
    by_contra hidden
    have erased : s.observed {x} = ∅ := by
      ext y
      simp only [ReportingSystem.mem_observed, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hx⟩
      exact hidden hx
    have survives : Survives A (s.observed {x}) := by simp [erased, Survives]
    duper [survives, faithful {x}, falsifier_excludes A (Finset.mem_singleton_self x) decisive]
  · intro visible d
    simp only [Survives, Finset.disjoint_left, ReportingSystem.mem_observed]
    duper [visible]

end Reports

section Detectors
open TruthEncounterAndEpistemicLight DisputeResolutionEngine

/-- The input is a unit excitation in one of two modes. A coherent detector
retains the complex amplitude at each output port. -/
def pulse {Port : Type*} (M : Matrix Port Bool ℂ) (b : Bool) : Port → ℂ :=
  M.mulVec (Pi.single b 1)

/-- A fact about the input mode has an exact detector at the output precisely
when the transfer matrix separates its two columns. -/
theorem coherent_mode_recovery {Port : Type*} (M : Matrix Port Bool ℂ) :
    (∃ event : Set (Port → ℂ), {true} = pulse M ⁻¹' event) ↔ M.col true ≠ M.col false := by
  rw [truth_recoverable_iff_constant_on_fibers]
  change (∀ x y, pulse M x = pulse M y → (x = true ↔ y = true)) ↔ _
  have output (b : Bool) : pulse M b = M.col b := Matrix.mulVec_single_one M b
  constructor
  · intro fibers
    duper [output true, output false, fibers true false, (by decide : false ≠ true)]
  · intro distinct x y
    cases x <;> cases y <;> simp only [output]
    all_goals duper [distinct, (by decide : false ≠ true)]

/-- A one-port phase plate sends opposite phases to the same intensity.
Both input modes realize the observed unit magnitude. -/
theorem phase_blind_countermodel :
    ∃ M : Matrix Unit Bool ℂ,
      (∃ event : Set (Unit → ℂ), {true} = pulse M ⁻¹' event) ∧
      Underdetermined (fun b => ‖pulse M b ()‖ = 1) (· = true) := by
  let plate : Matrix Unit Bool ℂ := fun _ b => if b then Complex.I else -Complex.I
  have different : plate.col true ≠ plate.col false := by
    intro equal
    have im := congrArg (fun f : Unit → ℂ => (f ()).im) equal
    change Complex.I.im = (-Complex.I).im at im
    norm_num at im
  have magnitude (b : Bool) : ‖pulse plate b ()‖ = 1 := by
    have output : pulse plate b = plate.col b := Matrix.mulVec_single_one plate b
    rw [output]
    change ‖if b then Complex.I else -Complex.I‖ = 1
    cases b <;> simp
  refine ⟨plate, ?_, ⟨true, magnitude true, rfl⟩, ⟨false, magnitude false, by decide⟩⟩
  duper [coherent_mode_recovery plate, different]

/-- A normalized two-port Hadamard detector preserves inner products. Its two
coherent outputs differ, but their intensities agree at every port. -/
theorem lossless_phase_blind_countermodel :
    ∃ M : Matrix Bool Bool ℂ, M.conjTranspose * M = 1 ∧ M.col true ≠ M.col false ∧
      (∃ event : Set (Bool → ℂ), {true} = pulse M ⁻¹' event) ∧
      (fun i => ‖pulse M true i‖ ^ 2) = (fun i => ‖pulse M false i‖ ^ 2) := by
  let s : ℝ := Real.sqrt 2 / 2
  let M : Matrix Bool Bool ℂ := fun i j => if i && j then -(s : ℂ) else (s : ℂ)
  have pos : 0 < s := by dsimp [s]; positivity
  have normalized : (s : ℂ) * s + s * s = 1 := by
    exact_mod_cast (show s * s + s * s = 1 by
      dsimp [s]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have distinct : M.col true ≠ M.col false := by
    intro equal
    have h := congrArg (fun f : Bool → ℂ => (f true).re) equal
    change -s = s at h
    linarith
  refine ⟨M, ?_, distinct, (coherent_mode_recovery M).mpr distinct, ?_⟩
  · ext i j : 2
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply]
    cases i <;> cases j <;> simp [M, normalized]
  · funext i
    have output (b : Bool) : pulse M b = M.col b := Matrix.mulVec_single_one M b
    rw [output, output]
    change ‖M i true‖ ^ 2 = ‖M i false‖ ^ 2
    cases i <;> simp [M]

end Detectors

section PersonalRecords
open HumanBecomingAndDevelopment JusticeRedressAndFinality TimeCausationAndPersistence

variable {P N C : Type*}

/-- Bearing a claim across stages uses the quotient for identity. Its standing
at a different visit uses the developmental trajectory's grounding law. -/
theorem full_standing_across_stages {S T : Type*} [Preorder T] [PersistenceModel S T]
    (lives : Lives (Bearer S) N C) (g : Bearer S → N → PersonalStanding C)
    (grounded : ∀ p, Grounded (lives p).val g) {a b : S} (same : SameBearer a b)
    (worth : ℝ) (basic : Set C) (i j : ℕ)
    (anchor : FullAt worth basic (((lives (bearerOf a)).val.state i).moralStanding)) :
    FullAt worth basic (((lives (bearerOf b)).val.state j).moralStanding) := by
  let claim (p : Bearer S) := FullAt worth basic (((lives p).val.state i).moralStanding)
  have transport : claim (bearerOf a) ↔ claim (bearerOf b) :=
    (accountability_iff_sameBearer a b).mpr same claim
  have invariant := grounded_standing_invariant (grounded (bearerOf b))
  have extend : claim (bearerOf b) → FullAt worth basic (((lives (bearerOf b)).val.state j).moralStanding) :=
    fun h => fullAt_all_times invariant h j
  change claim (bearerOf a) at anchor
  duper [transport, extend, anchor]

open HumanBecomingAndDevelopment.Witnesses in
/-- At visits three and five the same bearer loses measured cognitive capacity.
The later visit retains unit worth and the basic claim attested at the first. -/
theorem standing_survives_measured_loss :
    let a : RenewalStage := ⟨true, 3⟩
    let b : RenewalStage := ⟨true, 5⟩
    ∃ lives : Lives (Bearer RenewalStage) Unit Unit,
      let first := ((lives (bearerOf a)).val.state a.tick)
      let later := ((lives (bearerOf b)).val.state b.tick)
      SameBearer a b ∧ a.tick < b.tick ∧ later.cognitiveCapacity < first.cognitiveCapacity ∧
        FullAt 1 {()} first.moralStanding ∧ FullAt 1 {()} later.moralStanding := by
  let lives : Lives (Bearer RenewalStage) Unit Unit := fun p =>
    ⟨.fromPractice p () stageClock observedPowers (fun _ _ => fullStanding)
       exposedLearner lifespanPractice (fun _ => 2), rfl⟩
  let a : RenewalStage := ⟨true, 3⟩
  let b : RenewalStage := ⟨true, 5⟩
  have same : SameBearer a b := (RenewalStage.lineage_iff_stock a b).mpr rfl
  have anchor : FullAt 1 {()} (((lives (bearerOf a)).val.state a.tick).moralStanding) :=
    ⟨rfl, Set.subset_univ _⟩
  refine ⟨lives, same, by decide, (by decide : (0 : Fin 101) < 100), anchor, ?_⟩
  exact full_standing_across_stages lives (fun _ _ => fullStanding) (fun _ _ => rfl)
    same 1 {()} a.tick b.tick anchor

variable [DecidableEq P]

/-- Assess a recorded deed relative to the subject of the justice ledger.
The other-author tag carries no identifying information in this projection. -/
def assessDeed (lives : Lives P N C) (subject : P) (a : Act P) (weight : ℕ) : AssessedAct := by
  letI : Decidable (KnowingRefusal lives a) := by
    unfold KnowingRefusal KnowingRefusalAt
    infer_instance
  exact ⟨if a.actor = subject then .subject else .other 0, decide (KnowingRefusal lives a), weight⟩

/-- Positive liability requires the same actor and an available alternative
at the time of the deed. A zero weight can mask a knowing refusal. -/
theorem liability_iff_developmental_refusal (lives : Lives P N C) (p : P) (a : Act P) (w : ℕ) :
    0 < (assessDeed lives p a w).liability ↔ a.actor = p ∧ KnowingRefusal lives a ∧ 0 < w := by
  classical
  have amount : (assessDeed lives p a w).liability =
      if a.actor = p ∧ KnowingRefusal lives a then w else 0 := by
    by_cases own : a.actor = p <;> by_cases refusal : KnowingRefusal lives a <;>
      simp [assessDeed, AssessedAct.liability, own, refusal]
  by_cases charge : a.actor = p ∧ KnowingRefusal lives a
  · rw [ite_eq_left charge] at amount
    duper [amount, charge]
  · rw [ite_eq_right charge] at amount
    duper [amount, charge, Nat.lt_irrefl 0]

/-- For a finite ledger of deliberate deeds, a positive personal liability
entry exists exactly when the developmental ledger records personal guilt. -/
theorem positive_entry_iff_recorded_guilt (lives : Lives P N C) (p : P) (deeds : List (Act P))
    (weight : Act P → ℕ) (positive : ∀ a ∈ deeds, 0 < weight a)
    (deliberate : ∀ a ∈ deeds, a.deliberateRefusal = true) :
    (∃ a ∈ deeds, 0 < (assessDeed lives p a (weight a)).liability) ↔
      (ActionHistory.ofActs lives deeds).PersonallyGuilty p := by
  rw [ActionHistory.ofActs_guilty_iff_of_deliberate lives deeds p deliberate]
  have atDeed (a : Act P) := liability_iff_developmental_refusal lives p a (weight a)
  constructor
  · rintro ⟨a, entry, charged⟩
    exact ⟨a, entry, by duper [atDeed a, charged]⟩
  · rintro ⟨a, entry, own, refusal⟩
    exact ⟨a, entry, by duper [atDeed a, positive a entry, own, refusal]⟩

open HumanBecomingAndDevelopment.Witnesses in
/-- The singleton history records guilt for a capable actor even when the deed
lacks the deliberate refusal required for a positive assessment. -/
theorem nondeliberate_deed_can_record_guilt_without_liability :
    let a := { refusal with deliberateRefusal := false }
    (ActionHistory.ofActs sharedLives [a]).PersonallyGuilty true ∧
      (assessDeed sharedLives true a 1).liability = 0 := by
  refine ⟨⟨0, rfl, rfl, ⟨rfl, by decide⟩, by decide⟩, ?_⟩
  rfl

open HumanBecomingAndDevelopment.Witnesses in
/-- The same actor knowingly refuses at the recorded visit. A zero weight
erases the liability even for that deliberate refusal. -/
theorem zero_weight_masks_knowing_refusal :
    KnowingRefusal sharedLives refusal ∧ (assessDeed sharedLives true refusal 0).liability = 0 := by
  exact ⟨⟨rfl, rfl, by decide, rfl, rfl, ⟨by decide, by decide, by decide⟩, by decide⟩, rfl⟩

open HumanBecomingAndDevelopment.Witnesses in
/-- Keeping actor, demand and unit weight fixed, moving the occurrence from
visit zero to the exhausted fifth visit changes the assessed liability. -/
theorem replay_at_exhausted_visit_loses_liability :
    (assessDeed sharedLives true refusal 1).liability = 1 ∧
      (assessDeed sharedLives true { refusal with time := 5 } 1).liability = 0 := by
  refine ⟨rfl, Nat.eq_zero_of_not_pos fun positive => ?_⟩
  exact later_loss_preserves_prior_attribution.2
    ((liability_iff_developmental_refusal _ _ _ _).mp positive).2.1

/-- A finite original assessment and proportionate perpetual exclusion require
a personal knowing refusal dated at or after every cutoff. Empty slots carry no charge. -/
theorem proportionate_exclusion_requires_dated_refusal (lives : Lives P N C) (p : P)
    (deed : ℕ → Option (Act P)) (weight : ℕ → ℕ) (h : MoralHistory) (cut : ℕ)
    (record : ∀ t ≥ cut, h.acts t = (deed t).map (fun a => assessDeed lives p a (weight t)))
    (dated : ∀ t ≥ cut, ∀ a, deed t = some a → a.time = t)
    (bounded : ¬ h.infiniteGravity) (proportionate : StrictFiniteProportionality h)
    (excluded : PerpetualConsciousExclusion h) :
    ∃ t ≥ cut, ∃ a, deed t = some a ∧ a.time = t ∧ a.actor = p ∧
      KnowingRefusal lives a ∧ 0 < weight t := by
  obtain ⟨t, late, act, entry, own, fault, positive⟩ :=
    proportionate_exclusion_requires_later_acts excluded proportionate bounded cut
  rw [record t late] at entry
  obtain ⟨a, present, rfl⟩ := Option.map_eq_some_iff.mp entry
  have charged : 0 < (assessDeed lives p a (weight t)).liability := by
    simpa only [AssessedAct.liability, own, fault, and_self, ite_true] using positive
  exact ⟨t, late, a, present, dated t late a present,
    (liability_iff_developmental_refusal lives p a (weight t)).mp charged⟩

/-- Exhaustion at the ledger date of every occupied late slot rules out
proportionate perpetual exclusion under finite original gravity. -/
theorem exhausted_tail_excludes_perpetual_exclusion (lives : Lives P N C) (p : P)
    (deed : ℕ → Option (Act P)) (weight : ℕ → ℕ) (h : MoralHistory) (cut : ℕ)
    (record : ∀ t ≥ cut, h.acts t = (deed t).map (fun a => assessDeed lives p a (weight t)))
    (dated : ∀ t ≥ cut, ∀ a, deed t = some a → a.time = t)
    (exhausted : ∀ t ≥ cut, ∀ a, deed t = some a →
      ((lives a.actor).val.state t).usableBandwidth ≤ a.noise)
    (bounded : ¬ h.infiniteGravity) (proportionate : StrictFiniteProportionality h) :
    ¬ PerpetualConsciousExclusion h := by
  intro excluded
  obtain ⟨t, late, a, present, atDate, _, refusal, _⟩ :=
    proportionate_exclusion_requires_dated_refusal lives p deed weight h cut record dated
      bounded proportionate excluded
  unfold KnowingRefusal at refusal
  rw [atDate] at refusal
  exact no_knowing_refusal_at_exhaustion (exhausted t late a present) refusal

end PersonalRecords

section Provision
open InstitutionsPowerAndAccountability GoodPrivationAndSuffering
open DDF.Foundations.ResourceAllocationAndFairness

variable {B : Type*}

/-- The first allocation fixes both the entitlement and the acute receipt.
The review measures the second receipt for that same bearer. -/
def deliveryReview (first next : ProvisionPipeline B) : WelfareHistory B :=
  ⟨first.entitled, first.delivered, next.delivered⟩

/-- With unchanged entitlements, equality of aggregate flows detects repair
of every original shortfall, provided every unaffected bearer keeps delivery. -/
theorem total_iff_shortfalls_restored (p q : ProvisionPipeline B) (cohort : Finset B)
    (stable : p.entitled = q.entitled)
    (retained : ∀ b ∈ cohort, p.FullyReached b → q.FullyReached b) :
    (∑ b ∈ cohort, q.delivered b) = ∑ b ∈ cohort, q.entitled b ↔
      ∀ b ∈ cohort, p.delivered b < p.entitled b → SubsequentRestoration (deliveryReview p q) b := by
  rw [← q.full_delivery_iff_total]
  have rest (b : B) : SubsequentRestoration (deliveryReview p q) b ↔
      p.delivered b < p.entitled b ∧ q.FullyReached b := by
    change 0 < max 0 (p.entitled b - p.delivered b) ∧ p.entitled b ≤ q.delivered b ↔ _
    simp only [lt_max_iff, lt_irrefl, false_or, sub_pos, ProvisionPipeline.FullyReached]
    rw [congrFun stable b]
  have gap (b : B) : ¬ p.FullyReached b ↔ p.delivered b < p.entitled b := not_le
  constructor
  · intro paid b member missed
    duper [rest b, paid b member, missed]
  · intro restored b member
    duper [rest b, gap b, restored b member, retained b member]

/-- Feasibility with delivery friction has a welfare interpretation even when
the acute receipts came from a different allocation. -/
theorem budget_iff_individual_redress (p : ProvisionPipeline B) (fee : B → ℝ)
    (cohort : Finset B) (budget : ℝ) (cost : FloorOn cohort 0 fee) :
    BudgetFeasible cohort p.entitled fee budget ↔
      ∃ q : ProvisionPipeline B, q.entitled = p.entitled ∧
        (∀ b ∈ cohort, IndividualRedress (deliveryReview p q) b) ∧
        ∑ b ∈ cohort, (q.allocated b + fee b) ≤ budget := by
  have entitled (b : B) := ((p.nonnegative b).trans (p.funded b)).trans (p.authorized b)
  rw [ProvisionPipeline.full_service_with_friction_iff p.entitled fee entitled cohort budget cost]
  have translates (q : ProvisionPipeline B) (eqn : q.entitled = p.entitled) (b : B) :
      q.FullyReached b ↔ IndividualRedress (deliveryReview p q) b := by
    change q.entitled b ≤ q.delivered b ↔ p.entitled b ≤ q.delivered b
    rw [eqn]
  constructor
  · rintro ⟨q, stable, paid, funds⟩
    exact ⟨q, stable, fun b hb => by duper [translates q stable b, paid b hb], funds⟩
  · rintro ⟨q, stable, restored, funds⟩
    exact ⟨q, stable, fun b hb => by duper [translates q stable b, restored b hb], funds⟩

/-- More total receipts and more funding for the injured bearer are jointly
compatible with that bearer receiving zero and failing individual redress. -/
theorem utilization_can_hide_unredressed_loss (u : ℝ) (scale : 0 < u) :
    ∃ p q : ProvisionPipeline Bool, p.entitled = q.entitled ∧
      (∑ b ∈ ({true, false} : Finset Bool), p.delivered b) <
        (∑ b ∈ ({true, false} : Finset Bool), q.delivered b) ∧
      p.allocated true < q.allocated true ∧ q.delivered true = 0 ∧
      ¬ IndividualRedress (deliveryReview p q) true := by
  obtain ⟨p, q, _, stable, owed, _, _, _, gain, funding, _, _, unpaid⟩ :=
    ProvisionPipeline.utilization_gain_can_exclude_most_vulnerable u scale
  have deficit : ¬ IndividualRedress (deliveryReview p q) true := by
    change ¬ p.entitled true ≤ q.delivered true
    rw [stable, unpaid]
    exact not_le_of_gt owed
  exact ⟨p, q, by duper [stable, gain, funding, unpaid, deficit]⟩

end Provision

section Fields
open Filter
open DisputeResolutionEngine.Landau
open DDF.Foundations.DynamicalSystemsAndControl
open JusticeRedressAndFinality

/-- On the right-favored branch the squared threshold identifies the field
uniquely. At that field a negative double stationary point actually exists. -/
theorem biased_fold_iff (h : ℝ) (favored : RightLower h) :
    (∃ x : ℝ, x < 0 ∧ deriv (V h) x = 0 ∧ deriv (deriv (V h)) x = 0) ↔ 27 * h ^ 2 = 4 := by
  have positive := (signed_bias_iff h).mpr favored
  have necessary := preference_and_stationary_resistance.2.1 h
  obtain ⟨k, x, hk, hx, slope, curvature, _, threshold⟩ := negative_well_fold_realized
  constructor
  · duper [necessary]
  · intro atFold
    have squares : h ^ 2 = k ^ 2 := by linarith only [threshold, atFold]
    have same := (sq_eq_sq₀ positive.le hk.le).mp squares
    exact ⟨x, by duper [same, hx, slope, curvature]⟩

/-- A stationary gradient-flow solution stays on the more expensive side
for all time. -/
theorem biased_flow_can_stay_uphill :
    ∃ (h : ℝ) (path : ℝ → ℝ), RightLower h ∧
      IsIntegralCurve path (fun _ x => -deriv (V h) x) ∧
      ∀ t, path t < 0 ∧ V h (-path t) < V h (path t) := by
  let h : ℝ := 21 / 64
  let x : ℝ := -(3 / 4)
  have field : 0 < h := by norm_num [h]
  have neg : x < 0 := by norm_num [x]
  have cheaper : V h (-x) < V h x := by
    have gap := reflection_gap h x
    linarith only [gap, mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 2) field) neg]
  have curve : IsIntegralCurve (fun _ : ℝ => x) (fun _ y => -deriv (V h) y) := by
    convert preference_and_stationary_resistance.2.2.2 using 1
    norm_num [h, x]
  refine ⟨h, fun _ => x, ?_, curve, fun _ => ?_⟩
  · duper [signed_bias_iff h, field]
  · duper [neg, cheaper]

/-- At the same bias, a flow starting at minus one moves on an open interval
around zero while its reflection still has lower energy throughout. -/
theorem moving_biased_flow_can_stay_uphill_locally :
    let h : ℝ := 21 / 64
    ∃ (path : ℝ → ℝ) (l u : ℝ), 0 ∈ Set.Ioo l u ∧ path 0 = -1 ∧
      IsIntegralCurveOn path (fun _ x => -deriv (V h) x) (Set.Ioo l u) ∧
      (∀ t ∈ Set.Ioo l u, path t < 0 ∧ V h (-path t) < V h (path t)) ∧
      ∃ t ∈ Set.Ioo l u, path t ≠ path 0 := by
  let h : ℝ := 21 / 64
  have smooth : ContDiffAt ℝ 1 (fun x => -deriv (V h) x) (-1) := by
    simp_rw [(hasDerivAt_V h _).deriv]
    fun_prop
  obtain ⟨path, start, ε, pos, ode⟩ :=
    smooth.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at ode
  have interior : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr pos, pos⟩
  have initial := ode 0 interior
  have negative := initial.continuousAt.tendsto.eventually_lt_const
    (show path 0 < 0 by rw [start]; norm_num)
  obtain ⟨l, u, zeroIn, valid⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhds interior.1 interior.2) negative).exists_Ioo_subset
  refine ⟨path, l, u, zeroIn, start, fun t ht => (ode t (valid ht).1).hasDerivWithinAt, ?_, ?_⟩
  · intro t ht
    have neg := (valid ht).2
    refine ⟨neg, sub_neg.mp ?_⟩
    rw [reflection_gap]
    exact mul_neg_of_pos_of_neg (by norm_num [h] : 0 < 2 * h) neg
  · by_contra! constant
    have flat : path =ᶠ[nhds 0] (fun _ => path 0) :=
      Filter.mem_of_superset (Ioo_mem_nhds zeroIn.1 zeroIn.2) fun t ht => constant t ht
    have slope := flat.deriv_eq
    rw [initial.deriv, start, (slope_at_zero_field_wells h).1] at slope
    norm_num [h] at slope

end Fields

section Evidence
open WorldviewComparisonEngine DisputeResolutionEngine MindModelAndArtificialAgency
open DDF.Foundations.ProbabilityAndBayesianInference
open MeasureTheory ProbabilityTheory Filter

/-- At update `n + 1` the signal uses exactly the first `n + 1` available
likelihood ratios. Once the schedule ends the full signal stays fixed. -/
def prefixForecast (r start prior : ℝ) (ratios : List ℝ) : ℕ → ℝ
  | 0 => start
  | n + 1 =>
    let previous := prefixForecast r start prior ratios n
    previous + (1 - r) * (PosteriorOdds prior (ratios.take (n + 1)) - previous)

/-- The next tracking error is bounded by the retained fraction of the
previous error plus the change in prefix odds, both measured before updating. -/
theorem prefixForecast_tracking_bound {r : ℝ} (lo : 0 ≤ r) (start prior : ℝ)
    (ratios : List ℝ) (n : ℕ) :
    let estimate := prefixForecast r start prior ratios
    let odds := fun k => PosteriorOdds prior (ratios.take k)
    |estimate (n + 1) - odds (n + 1)| ≤ r * (|estimate n - odds n| + |odds n - odds (n + 1)|) := by
  intro estimate odds
  have residual : estimate (n + 1) - odds (n + 1) = r * (estimate n - odds (n + 1)) := by
    change estimate n + (1 - r) * (odds (n + 1) - estimate n) - odds (n + 1) = _
    ring
  rw [residual, abs_mul, abs_of_nonneg lo]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) lo

private theorem prefixForecast_after_last (r start prior : ℝ) (ratios : List ℝ) (n : ℕ) :
    prefixForecast r start prior ratios (n + ratios.length) =
      forecast r (PosteriorOdds prior ratios) (prefixForecast r start prior ratios ratios.length) n := by
  induction n with
  | zero => simp [forecast]
  | succ n ih =>
    rw [Nat.succ_add, prefixForecast, forecast, ih, List.take_of_length_le (by omega)]

/-- A forecaster tracking successive prefix odds eventually makes the correct
threshold decision for any separating cut on the joint conditional odds.
Distinct observations in the schedule may be statistically dependent. -/
theorem forecast_separates_conditional_odds {D S O C Test Ω : Type*} [DecidableEq S]
    [MeasurableSpace Ω] {R : EvidenceRegister D S O} (schedule : Schedule R)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (event : S → O → Set Ω) {H K : Set Ω}
    {A B : WorldviewAccount C Test R} (ha : Realizes schedule μ event H A)
    (hb : Realizes schedule μ event K B) (r start cut : ℝ) (lo : 0 ≤ r) (hi : r < 1) :
    let J := jointEvidence (schedule.items.map (R.event event))
    let target := (μ[H | J]).toReal / (μ[K | J]).toReal
    let estimate := prefixForecast r start (A.priorWeight / B.priorWeight)
      (schedule.items.map (likelihoodRatio A B))
    (cut < target → ∀ᶠ n in atTop, cut < estimate n) ∧
      (target < cut → ∀ᶠ n in atTop, estimate n < cut) := by
  dsimp only
  have calibrated := posteriorOdds_eq_conditional_odds schedule μ event ha hb
  let prior := A.priorWeight / B.priorWeight
  let ratios := schedule.items.map (likelihoodRatio A B)
  have limit : Tendsto (prefixForecast r start prior ratios) atTop (𝓝 (PosteriorOdds prior ratios)) := by
    apply (tendsto_add_atTop_iff_nat ratios.length).mp
    simp_rw [prefixForecast_after_last]
    exact forecast_tendsto lo hi _ _
  rw [← posteriorOdds_eq_kernel A B schedule, calibrated] at limit
  exact ⟨limit.eventually_const_lt, limit.eventually_lt_const⟩

/-- Retain every trial except number two in the irreducible-value panel. -/
def maskValueTrial (r : BenchmarkRecord) : BenchmarkRecord := fun d =>
  if d = .irreducibleValue then (r d).erase 2 else r d

/-- In this benchmark fiber a single missing observation is an exact hinge
for posterior odds above one. The witnesses give 27/16 and 9/16. -/
theorem missing_trial_is_exact_odds_hinge :
    ExactHinge
      (fun r => maskValueTrial r = maskValueTrial (representativeRecord .AgnosticSuspension))
      (fun r => 1 < posteriorOdds (benchmarkAccount r .GenericTheism)
        (benchmarkAccount r .AgnosticSuspension))
      (fun r => 2 ∈ r .irreducibleValue) := by
  let g := representativeRecord .GenericTheism
  let s := representativeRecord .AgnosticSuspension
  let v := EvidenceDomain.irreducibleValue
  let wins (r : BenchmarkRecord) := 1 < posteriorOdds (benchmarkAccount r .GenericTheism)
    (benchmarkAccount r .AgnosticSuspension)
  obtain ⟨off, flip, absent, high, low⟩ := one_observation_changes_winner
  change ∀ d, d ≠ v → g d = s d at off
  change g v = insert 2 (s v) at flip
  change 2 ∉ s v at absent
  have yes : wins g := by unfold wins g; rw [high]; norm_num
  have no : ¬ wins s := by unfold wins s; rw [low]; norm_num
  have agrees : maskValueTrial g = maskValueTrial s := by
    funext d
    by_cases hd : d = v
    · subst d
      change (g v).erase 2 = (s v).erase 2
      rw [flip, Finset.erase_insert absent, Finset.erase_eq_of_notMem absent]
    · simp [maskValueTrial, show d ≠ .irreducibleValue from hd, off d hd]
  apply exactHinge_iff.mpr
  refine ⟨⟨⟨g, agrees, yes⟩, ⟨s, rfl, no⟩⟩, ?_⟩
  intro r same
  change (2 ∈ r v ↔ wins r)
  have erased : (r v).erase 2 = (s v).erase 2 := by
    simpa [maskValueTrial, v] using congrFun same v
  rw [Finset.erase_eq_of_notMem absent] at erased
  have outside (d : EvidenceDomain) (hd : d ≠ v) : r d = s d := by
    simpa [maskValueTrial, show d ≠ .irreducibleValue from hd] using congrFun same d
  by_cases picked : 2 ∈ r v
  · have atValue := Finset.insert_erase picked
    rw [erased, ← flip] at atValue
    have completion : r = g := by
      funext d
      by_cases hd : d = v
      · exact hd ▸ atValue.symm
      · exact (outside d hd).trans (off d hd).symm
    duper [completion, yes, picked]
  · rw [Finset.erase_eq_of_notMem picked] at erased
    have completion : r = s := by
      funext d
      by_cases hd : d = v
      · exact hd ▸ erased
      · exact outside d hd
    duper [completion, no, picked]

end Evidence

/- The local constant map includes private and generated theorems. -/
run_cmd do
  let suite := `DDF.FormalTests.DuperRealitySuite
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut publicCount := 0
  for (name, info) in (← Lean.getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      count := count + 1
      if name.getPrefix == suite then publicCount := publicCount + 1
      let dependencies ← Lean.collectAxioms name
      for dep in dependencies do
        unless allowed.contains dep do
          throwError "{name} depends on {dep}"
  unless publicCount ≥ 20 do
    throwError "Expected at least 20 public theorems, found {publicCount}"
  Lean.logInfo m!"Checked the foundational dependencies of {count} local theorems ({publicCount} public)."

end
end DDF.FormalTests.DuperRealitySuite
