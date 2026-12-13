/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.MetaphysicsAndTheology.ContingencyCollapseTrilemmaAndElectiveAgency
import DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy

/-!
# Rooted decisions and intrinsic gain

In systems theology, the contingent-creation trilemma
(`ContingencyCollapseTrilemmaAndElectiveAgency`) classifies lottery mass on creation profiles.
Here an experimental law supplies questions to the root of the fixed creative foundation. A
procedure sees the signal and goal, elects a world, and earns its score from the beings
actually created there. The experimental law is specified independently of either creation
system's metaphysical lottery.

The extraction experiment holds the grounding order fixed and varies the root's realized
stock. Its ceiling, available transfers, and the bridge from aseity to saturation each
have an explicit mathematical role.
-/

namespace DDF.UnifiedReality.JusticeAndInstitutions.RootedDecisionAndIntrinsicGain

open DDF.UnifiedReality.MetaphysicsAndTheology.ContingencyCollapseTrilemmaAndElectiveAgency
  (SimpleNecessaryCreationSystem GenuineContingency DeterministicImpersonalRegime
   BruteStochasticChanceRegime ExtrinsicNonStochasticSelectionRegime
   branch2StochasticSystem branch3ElectiveSystem
   fairBoolLaw diracLaw profileMass contingent_creation_trilemma
   contingent_creation_trilemma_all_three_branches_inhabited genuineContingency_iff_not_modalCollapse)
open DDF.UnifiedReality.MetaphysicsAndTheology.MoralPerfectionNonCoerciveLoveAndTheodicy
  (fixedFoundation fixed_foundation_realizes_rungs_zero_through_seven)
open DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
  (jointFourPillarWitness fourPillar_constructive_joint_witness)
open DDF.Rivals.ClassicalThomisticSimplicity
  (GroundOrder Aseity Agency DivineSimplicity CreativeLaws same_intrinsic_act)
open DDF.Foundations.FiniteProbabilityAndTilting
  (FiniteLaw prodLaw expectation eventProb expectation_prod_mul eventProb_prod_left eventProb_prod_right
   expectation_congr expectation_const)
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)

/-! ## What the dispersion classifier observes -/

/-- Both witnesses have the very same world-indexed grounding and creative agency.
The alternative world's mass and the actual profile's mass distinguish the lotteries. -/
theorem branch2_and_branch3_share_grounding_and_agency :
    branch2StochasticSystem.orders = branch3ElectiveSystem.orders ∧
    branch2StochasticSystem.agency = branch3ElectiveSystem.agency ∧
    branch2StochasticSystem.actual = true ∧
    branch3ElectiveSystem.actual = true ∧
    branch2StochasticSystem.lottery.prob false = 1 / 2 ∧
    branch3ElectiveSystem.lottery.prob false = 0 ∧
    branch2StochasticSystem.lottery ≠ branch3ElectiveSystem.lottery ∧
    profileMass branch2StochasticSystem true = 1 / 2 ∧
    profileMass branch3ElectiveSystem true = 1 ∧
    BruteStochasticChanceRegime branch2StochasticSystem ∧
    ExtrinsicNonStochasticSelectionRegime branch3ElectiveSystem := by
  obtain ⟨_, two, three⟩ := contingent_creation_trilemma_all_three_branches_inhabited
  have half : branch2StochasticSystem.lottery.prob false = 1 / 2 := rfl
  have zero : branch3ElectiveSystem.lottery.prob false = 0 := by
    norm_num [branch3ElectiveSystem, diracLaw]
  refine ⟨rfl, rfl, rfl, rfl, half, zero, ?_, two.2.2.2.1, three.2.1.2.2, two.2.1, three.2.1⟩
  intro eqLaw
  have same := congrArg (fun law : FiniteLaw ℝ Bool => law.prob false) eqLaw
  change branch2StochasticSystem.lottery.prob false = branch3ElectiveSystem.lottery.prob false at same
  linarith

/-- Genuine contingency rules out the deterministic branch, and full support rules out
the zero-mass alternative required by the elective branch. -/
theorem full_support_contingent_forces_branch_two
    {World Being Power Creature : Type} [Fintype World]
    (S : SimpleNecessaryCreationSystem World Being Power Creature) (hP : S.Premises)
    (hc : GenuineContingency S.agency) (full : ∀ w, 0 < S.lottery.prob w) :
    BruteStochasticChanceRegime S ∧
    ¬ DeterministicImpersonalRegime S ∧
    ¬ ExtrinsicNonStochasticSelectionRegime S := by
  obtain ⟨_, branches, excl12, _, excl23, collapse, _, selected⟩ := contingent_creation_trilemma S hP
  rcases branches with det | chance | elective
  · exact ((genuineContingency_iff_not_modalCollapse S.agency).1 hc (collapse det).1).elim
  · exact ⟨chance, fun h1 => excl12 ⟨h1, chance⟩, fun h3 => excl23 ⟨chance, h3⟩⟩
  · obtain ⟨_, _, _, _, _, _, _, ⟨w, zero, _⟩, _⟩ := selected elective
    exact ((ne_of_gt (full w)) zero).elim

/-! ## A source-generated election on the fixed foundation -/

/-- The three exogenous coordinates are the hidden fact, sensor fidelity, and goal.
A true goal rewards reversing the fact. A false goal rewards matching it. -/
abbrev TrialDraw := (Bool × Bool) × Bool

def TrialDraw.truth (d : TrialDraw) : Bool := d.1.1
def TrialDraw.goal (d : TrialDraw) : Bool := d.2
def TrialDraw.signal (d : TrialDraw) : Bool := if d.1.2 then d.truth else !d.truth

def fairTrialBit : FiniteLaw ℚ Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by rw [Fintype.sum_bool]; norm_num

def sensorFidelity : FiniteLaw ℚ Bool where
  prob b := if b then 3 / 4 else 1 / 4
  nonneg b := by cases b <;> norm_num
  sum_one := by rw [Fintype.sum_bool]; norm_num

def questionLaw : FiniteLaw ℚ TrialDraw :=
  prodLaw (prodLaw fairTrialBit sensorFidelity) fairTrialBit

/-- Each fact-goal cell has mass one quarter, with three quarters of that mass giving
the correct signal. Every statistic of the fact and noise factors from every goal statistic. -/
theorem trial_inputs_are_independent_and_signal_is_calibrated :
    (∀ (X : Bool × Bool → ℚ) (Y : Bool → ℚ),
      expectation questionLaw (fun d => X d.1 * Y d.goal) =
        expectation (prodLaw fairTrialBit sensorFidelity) X * expectation fairTrialBit Y) ∧
    (∀ h g : Bool,
      eventProb questionLaw (fun d => d.truth = h ∧ d.goal = g) = 1 / 4 ∧
      eventProb questionLaw (fun d => d.truth = h ∧ d.goal = g ∧ d.signal = h) = 3 / 16) ∧
    eventProb questionLaw (fun d => d.signal = d.truth) = 3 / 4 := by
  refine ⟨expectation_prod_mul _ _, by decide +kernel, ?_⟩
  let correct (p : Bool × Bool) := (if p.2 then p.1 else !p.1) = p.1
  exact (eventProb_prod_left (prodLaw fairTrialBit sensorFidelity) fairTrialBit correct).trans
    (by decide +kernel)

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- The procedure is the only intervention variable. It receives two pre-choice bits.
The election and both roster readouts below are derived for every such procedure. -/
structure RootDecisionTrial where
  policy : Bool → Bool → Bool

def RootDecisionTrial.election (T : RootDecisionTrial) (d : TrialDraw) : Bool :=
  T.policy d.signal d.goal

/-- The source's terminating act executes its policy on the available evidence. The
created side reads the foundation's independent existence ledger at the resulting world. -/
noncomputable def RootDecisionTrial.agency (T : RootDecisionTrial) : Agency TrialDraw (Fin 4) (Fin 4) where
  essence := fixedFoundation.source
  esse d := fixedFoundation.agency.esse (T.election d)
  intellect d := fixedFoundation.agency.intellect (T.election d)
  will d := fixedFoundation.agency.will (T.election d)
  terminates d a x := a = fixedFoundation.source ∧ x ∈ fixedFoundation.plans (T.policy d.signal d.goal)
  created d := fixedFoundation.agency.created (T.election d)

theorem root_trial_realizes_source_agency (T : RootDecisionTrial) :
    DivineSimplicity T.agency ∧ CreativeLaws T.agency := by
  have elective := fixed_foundation_realizes_rungs_zero_through_seven.2.2.2
  exact ⟨fun d => elective.2.1 (T.election d),
    ⟨fun {d x} h => elective.1.efficacy (w := T.election d) h,
     fun {d x} h => elective.1.sourcing (w := T.election d) h⟩⟩

/-- Independently read the finite roster from the foundation's created-being predicate. -/
noncomputable def RootDecisionTrial.createdRoster (T : RootDecisionTrial) (d : TrialDraw) :
    Finset (Fin 4) := by
  classical
  exact Finset.univ.filter (T.agency.created d)

/-- Election commutes with creation pointwise. For the common effect at being 2 the
aseitic root is the unique terminating actor, under every procedure and every draw. -/
theorem root_election_commutes_with_creation (T : RootDecisionTrial) (d : TrialDraw) :
    T.createdRoster d = fixedFoundation.plans (T.policy d.signal d.goal) ∧
    (∀ x, x ∈ T.createdRoster d ↔ fixedFoundation.agency.created (T.election d) x) ∧
    fixedFoundation.elect (T.election d) = T.policy d.signal d.goal ∧
    Aseity fixedFoundation.cosmos.ground fixedFoundation.source ∧
    (∀ a x, T.agency.terminates d a x ↔
      a = fixedFoundation.source ∧ x ∈ T.createdRoster d) ∧
    (∀ a, fixedFoundation.agency.terminates (T.election d) a 2 ↔ a = fixedFoundation.source) := by
  classical
  have foundation := fixed_foundation_realizes_rungs_zero_through_seven
  have creative := (root_trial_realizes_source_agency T).2
  have memRoster (x) : x ∈ T.createdRoster d ↔ fixedFoundation.agency.created (T.election d) x := by
    change x ∈ Finset.univ.filter (T.agency.created d) ↔ T.agency.created d x
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩⟩
  have roster : T.createdRoster d = fixedFoundation.plans (T.election d) := by
    ext x
    exact (memRoster x).trans ⟨fun h => (creative.sourcing (w := d) h).2,
      fun h => creative.efficacy (w := d) ⟨rfl, h⟩⟩
  have common : (2 : Fin 4) ∈ fixedFoundation.plans (T.election d) := by
    cases T.election d <;> decide
  refine ⟨roster, memRoster, rfl, (foundation.2.1.2.1 _).2 rfl, ?_, ?_⟩
  · intro a x
    rw [roster]
    rfl
  · exact fun _ => ⟨And.left, fun h => ⟨h, common⟩⟩

def desiredBit (truth reverse : Bool) : Bool := if reverse then !truth else truth

def rootPolicy (signal reverse : Bool) : Bool := desiredBit signal reverse

def responsiveTrial : RootDecisionTrial := ⟨rootPolicy⟩

/-- Reward reads the presence of being 3. Its target depends only on the hidden truth
and the exogenous goal, so the elected action cannot set its own success criterion. -/
def rosterReward (truth reverse : Bool) (roster : Finset (Fin 4)) : ℚ :=
  if decide (3 ∈ roster) = desiredBit truth reverse then 1 else 0

noncomputable def RootDecisionTrial.score (T : RootDecisionTrial) : ℚ :=
  expectation questionLaw (fun d => rosterReward d.truth d.goal (T.createdRoster d))

def cellMass (signal goal : Bool) : ℚ :=
  eventProb questionLaw (fun d => d.signal = signal ∧ d.goal = goal)

/-- Payoff of electing a specified plan conditional on the observed signal and goal.
Both the restricted expectation and its denominator come from the same question law. -/
noncomputable def conditionalScore (signal goal action : Bool) : ℚ :=
  expectation questionLaw (fun d => if d.signal = signal ∧ d.goal = goal then
    rosterReward d.truth d.goal (fixedFoundation.plans action) else 0) / cellMass signal goal

theorem root_policy_unique_optimal_and_reverses_with_goal :
    (∀ s g, cellMass s g = 1 / 4 ∧
      conditionalScore s g (rootPolicy s g) = 3 / 4 ∧
      conditionalScore s g (!(rootPolicy s g)) = 1 / 4 ∧
      ∀ a, (∀ b, conditionalScore s g b ≤ conditionalScore s g a) ↔ a = rootPolicy s g) ∧
    ∀ s g, rootPolicy s (!g) = !(rootPolicy s g) := by
  decide +kernel

/-- Blindness permits arbitrary dependence on the goal. -/
def RootDecisionTrial.Blind (T : RootDecisionTrial) : Prop :=
  ∀ s g, T.policy s g = T.policy false g

private noncomputable def planScore (T : RootDecisionTrial) : ℚ :=
  expectation questionLaw (fun d => rosterReward d.truth d.goal (fixedFoundation.plans (T.election d)))

private theorem score_from_elected_plans (T : RootDecisionTrial) : T.score = planScore T :=
  expectation_congr fun d => congrArg (rosterReward d.truth d.goal)
    (root_election_commutes_with_creation T d).1

private theorem blind_score (T : RootDecisionTrial) (blind : T.Blind) : T.score = 4 / 8 := by
  let byGoal (a b : Bool) : RootDecisionTrial := ⟨fun _ g => if g then b else a⟩
  have fair : ∀ a b, planScore (byGoal a b) = 4 / 8 := by decide +kernel
  rw [score_from_elected_plans]
  refine Eq.trans ?_ (fair (T.policy false false) (T.policy false true))
  apply expectation_congr
  intro d
  have eqAct : T.election d = (byGoal (T.policy false false) (T.policy false true)).election d := by
    change T.policy d.signal d.goal = (if d.goal then T.policy false true else T.policy false false)
    rw [blind d.signal d.goal]
    cases d.goal <;> rfl
  rw [eqAct]

/-- The margin holds for each goal-dependent blind rule and for any independent finite
randomization over such rules. The seed distribution can have arbitrary real weights. -/
theorem root_policy_beats_every_blind_policy :
    responsiveTrial.score = 6 / 8 ∧
    (∀ T : RootDecisionTrial, T.Blind → T.score = 4 / 8 ∧ T.score < responsiveTrial.score) ∧
    (∀ {Seed : Type} [Fintype Seed] (μ : FiniteLaw ℝ Seed) (run : Seed → RootDecisionTrial),
      (∀ z, (run z).Blind) →
        expectation μ (fun z => ((run z).score : ℝ)) = 4 / 8 ∧
        expectation μ (fun z => ((run z).score : ℝ)) < (responsiveTrial.score : ℝ)) := by
  have optimal := (score_from_elected_plans responsiveTrial).trans
    (show planScore responsiveTrial = 6 / 8 by decide +kernel)
  refine ⟨optimal, ?_, ?_⟩
  · intro T blind
    have half := blind_score T blind
    exact ⟨half, by rw [half, optimal]; norm_num⟩
  · intro Seed _ μ run blind
    have each (z) : ((run z).score : ℝ) = 4 / 8 := by
      rw [blind_score (run z) (blind z)]
      norm_num
    have hExp : expectation μ (fun z => ((run z).score : ℝ)) = 4 / 8 :=
      (expectation_congr (μ := μ) each).trans (expectation_const μ (4 / 8))
    exact ⟨hExp, by rw [hExp, optimal]; norm_num⟩

def RootDecisionTrial.flipProcedure (T : RootDecisionTrial) : RootDecisionTrial :=
  ⟨fun s g => !(T.policy s g)⟩

/-- A procedure intervention changes the created roster exactly when its output changes
on that draw. Flipping the output changes every roster while retaining the intrinsic act. -/
theorem root_procedure_intervention_changes_created_roster (T : RootDecisionTrial) (d : TrialDraw) :
    (∀ U : RootDecisionTrial, U.createdRoster d = T.createdRoster d ↔ U.election d = T.election d) ∧
    T.flipProcedure.createdRoster d ≠ T.createdRoster d ∧
    fixedFoundation.agency.will (T.flipProcedure.election d) = fixedFoundation.agency.will (T.election d) := by
  have inj : Function.Injective fixedFoundation.plans := by
    unfold Function.Injective
    decide +kernel
  have same (U : RootDecisionTrial) :
      U.createdRoster d = T.createdRoster d ↔ U.election d = T.election d := by
    rw [(root_election_commutes_with_creation U d).1, (root_election_commutes_with_creation T d).1]
    exact inj.eq_iff
  refine ⟨same, ?_, same_intrinsic_act fixed_foundation_realizes_rungs_zero_through_seven.2.2.2.2.1 _ _⟩
  intro h
  have impossible := (same T.flipProcedure).1 h
  change (!T.election d) = T.election d at impossible
  exact (show ∀ b : Bool, (!b) ≠ b by decide) (T.election d) impossible

def RootDecisionTrial.electionMass (T : RootDecisionTrial) (w : Bool) : ℚ :=
  eventProb questionLaw (fun d => T.election d = w)

/-- The fair goal alone supplies a balanced blind election, with no access to the signal. -/
def goalOnlyTrial : RootDecisionTrial := ⟨fun _ g => g⟩

def constantTrial (coin : Bool) : RootDecisionTrial := ⟨fun _ _ => coin⟩

/-- The responsive rule, the goal-only rule, and an independent fair coin all have the
same election marginal. No readout of that marginal classifies above-chance performance. -/
theorem fixed_marginals_mechanism_swap :
    goalOnlyTrial.Blind ∧
    (∀ w, responsiveTrial.electionMass w = 1 / 2 ∧ goalOnlyTrial.electionMass w = 1 / 2) ∧
    responsiveTrial.electionMass = goalOnlyTrial.electionMass ∧
    responsiveTrial.score = 6 / 8 ∧ goalOnlyTrial.score = 4 / 8 ∧
    ((∀ w, eventProb (prodLaw questionLaw fairTrialBit)
        (fun p => (constantTrial p.2).election p.1 = w) = responsiveTrial.electionMass w) ∧
      expectation fairTrialBit (fun z => (constantTrial z).score) = 4 / 8) ∧
    ¬ ∃ readout : (Bool → ℚ) → Prop, ∀ T : RootDecisionTrial,
      readout T.electionMass ↔ 1 / 2 < T.score := by
  have blind : goalOnlyTrial.Blind := fun _ _ => rfl
  have atoms : ∀ w, responsiveTrial.electionMass w = 1 / 2 ∧ goalOnlyTrial.electionMass w = 1 / 2 := by
    decide +kernel
  have marginals := funext fun w => (atoms w).1.trans (atoms w).2.symm
  have best := root_policy_beats_every_blind_policy.1
  have half := (root_policy_beats_every_blind_policy.2.1 goalOnlyTrial blind).1
  refine ⟨blind, atoms, marginals, best, half, ⟨?_, ?_⟩, ?_⟩
  · intro w
    calc
      _ = eventProb fairTrialBit (fun b => b = w) :=
        eventProb_prod_right questionLaw fairTrialBit (fun b => b = w)
      _ = 1 / 2 := by cases w <;> decide +kernel
      _ = _ := (atoms w).1.symm
  · exact (expectation_congr (μ := fairTrialBit) fun z =>
      blind_score (constantTrial z) (fun _ _ => rfl)).trans (expectation_const _ _)
  · exact no_readout_of_fiber_split (observe := RootDecisionTrial.electionMass)
      (P := fun T => 1 / 2 < T.score) marginals (by rw [best]; norm_num) (by rw [half]; norm_num)

/-- Matching a metaphysical lottery to a trial marginal is an explicit comparison
between two laws on the same election alphabet. -/
def HasElectionLaw {Being Power Creature : Type}
    (S : SimpleNecessaryCreationSystem Bool Being Power Creature) (T : RootDecisionTrial) : Prop :=
  ∀ w, S.lottery.prob w = (T.electionMass w : ℝ)

theorem both_mechanisms_realize_branch_two_lotteries :
    HasElectionLaw branch2StochasticSystem responsiveTrial ∧
    HasElectionLaw branch2StochasticSystem goalOnlyTrial ∧
    ∀ {Being Power Creature : Type} (S : SimpleNecessaryCreationSystem Bool Being Power Creature),
      S.Premises → GenuineContingency S.agency →
      (HasElectionLaw S responsiveTrial ∨ HasElectionLaw S goalOnlyTrial) →
      BruteStochasticChanceRegime S ∧
      ¬ DeterministicImpersonalRegime S ∧
      ¬ ExtrinsicNonStochasticSelectionRegime S := by
  have atoms := fixed_marginals_mechanism_swap.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro w
    rw [(atoms w).1]
    norm_num [branch2StochasticSystem, fairBoolLaw]
  · intro w
    rw [(atoms w).2]
    norm_num [branch2StochasticSystem, fairBoolLaw]
  · intro Being Power Creature S hP hc compared
    apply full_support_contingent_forces_branch_two S hP hc
    intro w
    rcases compared with h | h
    · rw [h w, (atoms w).1]
      norm_num
    · rw [h w, (atoms w).2]
      norm_num

/-- An explicit finite table realizes the same observable decisions. -/
def lookupTrial : RootDecisionTrial where
  policy
    | false, false => false
    | false, true => true
    | true, false => true
    | true, true => false

/-- A finite lookup table implements the exact four optimal decisions and scores 6/8.
Conscious intentionality and personal authorship require their own explicit premises. -/
theorem finite_table_realizes_root_policy :
    lookupTrial.policy = rootPolicy ∧
    (∀ d, lookupTrial.createdRoster d = responsiveTrial.createdRoster d) ∧
    lookupTrial.score = 6 / 8 := by
  have policy : lookupTrial.policy = rootPolicy := by
    funext s g
    cases s <;> cases g <;> rfl
  have same : lookupTrial = responsiveTrial := congrArg RootDecisionTrial.mk policy
  exact ⟨policy, fun d => congrArg (fun T : RootDecisionTrial => T.createdRoster d) same,
    (congrArg RootDecisionTrial.score same).trans root_policy_beats_every_blind_policy.1⟩

/-! ## Extraction from a dependent creature -/

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Realized intrinsic stock and its ceiling are supplied independently of grounding. -/
structure IntrinsicStock where
  e : ℝ
  K : ℝ
  nonneg : 0 ≤ e
  bounded : e ≤ K

noncomputable def intrinsicGain (K e t : ℝ) : ℝ := min K (e + t) - e

theorem intrinsicGain_eq_min_gap (K e t : ℝ) : intrinsicGain K e t = min (K - e) t := by
  rw [intrinsicGain, ← min_sub_sub_right, add_sub_cancel_left]

def IntrinsicallySaturated {Being : Type} (stock : Being → IntrinsicStock) (g : Being) : Prop :=
  (stock g).e = (stock g).K

/-- The menu lists amounts available from each donor to each recipient. An extraction
requires a present donor strictly dependent on the recipient and a nonnegative amount. -/
def FeasibleExtraction {Being Power : Type} (G : GroundOrder Being Power)
    (menu : Being → Being → Set ℝ) (g donor : Being) (t : ℝ) : Prop :=
  Relation.TransGen G.prior g donor ∧ G.present donor ∧ t ∈ menu donor g ∧ 0 ≤ t

def ZeroPredatoryGain {Being Power : Type} (G : GroundOrder Being Power)
    (menu : Being → Being → Set ℝ) (stock : Being → IntrinsicStock) (g : Being) : Prop :=
  ∀ donor t, FeasibleExtraction G menu g donor t → intrinsicGain (stock g).K (stock g).e t = 0

private theorem zero_of_saturated {Being Power : Type} {G : GroundOrder Being Power}
    {menu : Being → Being → Set ℝ} {stock : Being → IntrinsicStock} {g : Being}
    (sat : IntrinsicallySaturated stock g) : ZeroPredatoryGain G menu stock g := by
  intro donor t feasible
  change (stock g).e = (stock g).K at sat
  rw [intrinsicGain_eq_min_gap, sat, sub_self, min_eq_left feasible.2.2.2]

/-- A positive feasible transfer detects every positive gap, however small. This
availability hypothesis is necessary for inferring saturation from zero gains. -/
theorem zero_predatory_gain_iff_saturated {Being Power : Type} (G : GroundOrder Being Power)
    (menu : Being → Being → Set ℝ) (stock : Being → IntrinsicStock) (g : Being)
    (positive : ∃ donor t, FeasibleExtraction G menu g donor t ∧ 0 < t) :
    ZeroPredatoryGain G menu stock g ↔ IntrinsicallySaturated stock g := by
  refine ⟨?_, zero_of_saturated⟩
  intro zero
  obtain ⟨donor, t, feasible, ht⟩ := positive
  have gain := zero donor t feasible
  rw [intrinsicGain_eq_min_gap] at gain
  change (stock g).e = (stock g).K
  by_contra deficit
  have gap := sub_pos.mpr (lt_of_le_of_ne (stock g).bounded deficit)
  exact (ne_of_gt (lt_min gap ht)) gain

/-- The bridge supplies the substantive claim about the aseitic root's realized good.
The forward implication applies even to menus without a positive transfer. -/
theorem aseity_plus_saturation_forbids_predatory_gain {Being Power : Type}
    (G : GroundOrder Being Power) (menu : Being → Being → Set ℝ)
    (stock : Being → IntrinsicStock) (g : Being) (hg : Aseity G g)
    (hSat : Aseity G g → IntrinsicallySaturated stock g) :
    ZeroPredatoryGain G menu stock g :=
  zero_of_saturated (hSat hg)

/-- The two valuations change only the source's realized stock. Every ceiling is one. -/
noncomputable def unitStock (fillRoot : Bool) (x : Fin 4) : IntrinsicStock where
  e := if fillRoot = true ∧ x = fixedFoundation.source then 1 else 0
  K := 1
  nonneg := by split <;> norm_num
  bounded := by split <;> norm_num

/-- Being 2 can supply the source any amount in the unit interval. -/
noncomputable def unitMenu (donor recipient : Fin 4) : Set ℝ :=
  if donor = 2 ∧ recipient = fixedFoundation.source then Set.Icc 0 1 else ∅

/-- Capacity at the source is top in both valuations. On the very same graph, the
unit transfer from being 2 gains one at stock zero and gains zero at stock one. -/
theorem aseity_without_saturation_permits_positive_extraction_gain :
    let G := fixedFoundation.cosmos.ground
    let g := fixedFoundation.source
    G = jointFourPillarWitness.ground ∧ Aseity G g ∧ fixedFoundation.capacity g = ⊤ ∧
    FeasibleExtraction G unitMenu g 2 1 ∧
    ¬ IntrinsicallySaturated (unitStock false) g ∧
    intrinsicGain (unitStock false g).K (unitStock false g).e 1 = 1 ∧
    0 < intrinsicGain (unitStock false g).K (unitStock false g).e 1 ∧
    ¬ ZeroPredatoryGain G unitMenu (unitStock false) g ∧
    IntrinsicallySaturated (unitStock true) g ∧ ZeroPredatoryGain G unitMenu (unitStock true) g := by
  dsimp only
  obtain ⟨_, _, _, roots, _, two, _, _, dependent⟩ := fourPillar_constructive_joint_witness.1
  have hg : Aseity fixedFoundation.cosmos.ground fixedFoundation.source := (roots 0).2 rfl
  have feasible : FeasibleExtraction fixedFoundation.cosmos.ground unitMenu fixedFoundation.source 2 1 := by
    rw [two] at dependent
    exact ⟨dependent, Or.inr (Or.inl rfl), by simp [unitMenu], zero_le_one⟩
  have gain : intrinsicGain (unitStock false fixedFoundation.source).K
      (unitStock false fixedFoundation.source).e 1 = 1 := by
    change min (1 : ℝ) (0 + 1) - 0 = 1
    norm_num
  have sat : IntrinsicallySaturated (unitStock true) fixedFoundation.source := rfl
  refine ⟨rfl, hg, ?_, feasible, ?_, gain, by rw [gain]; norm_num, ?_, sat, zero_of_saturated sat⟩
  · change (if (0 : Fin 4) = 0 then ⊤ else (0 : WithTop ℕ)) = ⊤
    simp
  · exact (zero_ne_one : (0 : ℝ) ≠ 1)
  · intro allZero
    exact one_ne_zero (gain.symm.trans (allZero 2 1 feasible))

/-! ## Transfers and joint witness -/

def wave14RootedDecisionTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.W14RDG.LOTTERIES" .layer0Ground .r2_causalRole
      ``contingent_creation_trilemma_all_three_branches_inhabited
      ``branch2_and_branch3_share_grounding_and_agency .leavesOpen
      ["Inferring a different grounding order or creative agency from these two branch labels"]
      "The grounding and agency agree. Actual-profile mass is one half versus one."
      "The procedure producing the election." "The concrete Wave 13 witnesses for branches two and three."
  , ConstraintTransfer.ofNames "XFER.W14RDG.SUPPORT" .informationalQuantumSubstrate .layer0Ground
      ``contingent_creation_trilemma ``full_support_contingent_forces_branch_two .forbids
      ["Classifying a genuinely contingent full-support population in branch one or three"]
      "Every such population satisfies the branch-two predicate."
      "Whether decisions respond to reasons." "The Wave 13 premises and positive mass at every world."
  , ConstraintTransfer.ofNames "XFER.W14RDG.BLIND" .informationalQuantumSubstrate .r6_organismicGoal
      ``expectation_const ``root_policy_beats_every_blind_policy .prices
      ["Reaching the responsive score by independent mixtures of signal-blind procedures"]
      "The responsive score is six eighths. Every blind rule and every independent finite mixture scores four eighths."
      "Conscious intentionality." "A fair fact, a three-quarter accurate signal, and an independent fair goal."
  , ConstraintTransfer.ofNames "XFER.W14RDG.INTERVENTION" .layer0Ground .r2_causalRole
      ``same_intrinsic_act ``root_procedure_intervention_changes_created_roster .shapes
      ["Identifying an invariant intrinsic act with an invariant created roster"]
      "At fixed inputs the rosters differ exactly when the procedures' elections differ. Flipping the procedure changes each roster."
      "The personal interpretation of the procedure." "The two distinct plans of the fixed creative foundation."
  , ConstraintTransfer.ofNames "XFER.W14RDG.MARGINAL" .informationalQuantumSubstrate .r6_organismicGoal
      ``no_readout_of_fiber_split ``fixed_marginals_mechanism_swap .leavesOpen
      ["Reading above-chance decision performance from marginal election frequencies"]
      "Both procedures elect each world with probability one half and their scores differ."
      "Which procedure generated a population with these marginals." "The responsive procedure and the goal-only blind rule."
  , ConstraintTransfer.ofNames "XFER.W14RDG.STOCK" .layer0Ground .r8_moralObligation
      ``fourPillar_constructive_joint_witness ``aseity_without_saturation_permits_positive_extraction_gain .leavesOpen
      ["Inferring realized saturation from aseity and top creative capacity alone"]
      "The same dependent donor supplies one unit. With ceiling one, stock zero gains one and stock one gains zero."
      "The bridge from aseity to realized intrinsic good." "The fixed foundation, its source, and present being two." ]

theorem wave14_rooted_decision_transfers_verified :
    ConstraintTransfer.CatalogOk "XFER.W14RDG." 6 wave14RootedDecisionTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

def RootedDecisionAndIntrinsicGainResults : Prop :=
  type_of% branch2_and_branch3_share_grounding_and_agency ∧
  type_of% (@full_support_contingent_forces_branch_two) ∧
  type_of% trial_inputs_are_independent_and_signal_is_calibrated ∧
  type_of% root_trial_realizes_source_agency ∧
  type_of% root_election_commutes_with_creation ∧
  type_of% root_policy_unique_optimal_and_reverses_with_goal ∧
  type_of% root_policy_beats_every_blind_policy ∧
  type_of% root_procedure_intervention_changes_created_roster ∧
  type_of% fixed_marginals_mechanism_swap ∧
  type_of% both_mechanisms_realize_branch_two_lotteries ∧
  type_of% finite_table_realizes_root_policy ∧
  type_of% intrinsicGain_eq_min_gap ∧
  type_of% (@zero_predatory_gain_iff_saturated) ∧
  type_of% (@aseity_plus_saturation_forbids_predatory_gain) ∧
  type_of% aseity_without_saturation_permits_positive_extraction_gain ∧
  (∀ v : IntrinsicStock, 0 ≤ v.e ∧ v.e ≤ v.K) ∧
  type_of% wave14_rooted_decision_transfers_verified

theorem wave14_rooted_decision_and_intrinsic_gain_master : RootedDecisionAndIntrinsicGainResults :=
  ⟨branch2_and_branch3_share_grounding_and_agency, @full_support_contingent_forces_branch_two,
   trial_inputs_are_independent_and_signal_is_calibrated, root_trial_realizes_source_agency,
   root_election_commutes_with_creation, root_policy_unique_optimal_and_reverses_with_goal,
   root_policy_beats_every_blind_policy, root_procedure_intervention_changes_created_roster,
   fixed_marginals_mechanism_swap, both_mechanisms_realize_branch_two_lotteries,
   finite_table_realizes_root_policy, intrinsicGain_eq_min_gap, @zero_predatory_gain_iff_saturated,
   @aseity_plus_saturation_forbids_predatory_gain, aseity_without_saturation_permits_positive_extraction_gain,
   fun v => ⟨IntrinsicStock.nonneg v, IntrinsicStock.bounded v⟩, wave14_rooted_decision_transfers_verified⟩

#ddf_witness wave14_rooted_decision_and_intrinsic_gain_master :
    let d : TrialDraw := ((true, true), false)
    let G := fixedFoundation.cosmos.ground
    let g := fixedFoundation.source
    (∃ T U : RootDecisionTrial, U.Blind ∧ T.electionMass = U.electionMass ∧
      T.score = 6 / 8 ∧ U.score = 4 / 8 ∧ 3 ∈ T.createdRoster d ∧ 3 ∉ U.createdRoster d) ∧
    Aseity G g ∧ FeasibleExtraction G unitMenu g 2 1 ∧
    ZeroPredatoryGain G unitMenu (unitStock true) g ∧
    intrinsicGain (unitStock false g).K (unitStock false g).e 1 = 1 := by
  dsimp only
  obtain ⟨_, _, _, _, commute, _, _, _, swap, _, _, _, _, bridge, ablation, _⟩ :=
    wave14_rooted_decision_and_intrinsic_gain_master
  obtain ⟨blind, _, same, best, half, _⟩ := swap
  obtain ⟨_, hg, _, feasible, _, gain, _, _, full, _⟩ := ablation
  refine ⟨⟨responsiveTrial, goalOnlyTrial, blind, same, best, half, ?_, ?_⟩,
    hg, feasible, bridge _ _ _ _ hg (fun _ => full), gain⟩
  · rw [(commute _ _).1]
    decide +kernel
  · rw [(commute _ _).1]
    decide +kernel

private def rootedDecisionCouplings : List (Lean.Name × Lean.Name) :=
  [ (``genuineContingency_iff_not_modalCollapse, ``full_support_contingent_forces_branch_two)
  , (``expectation_prod_mul, ``trial_inputs_are_independent_and_signal_is_calibrated)
  , (``eventProb_prod_left, ``trial_inputs_are_independent_and_signal_is_calibrated)
  , (``eventProb_prod_right, ``fixed_marginals_mechanism_swap)
  , (``fixed_foundation_realizes_rungs_zero_through_seven, ``root_election_commutes_with_creation)
  , (``expectation_congr, ``root_policy_beats_every_blind_policy) ]

end DDF.UnifiedReality.JusticeAndInstitutions.RootedDecisionAndIntrinsicGain

open DDF.UnifiedReality.JusticeAndInstitutions.RootedDecisionAndIntrinsicGain in
open DDF.Meta.KernelHygieneAndVacuityAudit (ModuleAuditConfig) in
#ddf_audit_frontier_module
  ({ label := "Rooted Decision and Intrinsic Gain"
     master := some ``wave14_rooted_decision_and_intrinsic_gain_master
     requireMasterWitness := true
     requireMasterCoversPublic := true
     masterCoverExempt := []
     nonVacuousExempt := []
     bridgeIdPrefix := "XFER.W14RDG."
     expectedTransferCount := some 6
     requireAllFourKinds := true
     requireUniqueTargets := true
     reachabilityMode := .directPruned
     auditNonVacuous := true
     auditPrivateTheorems := true
     checkAllLocalStructures := true
     checkStructureFieldsLive := [``RootDecisionTrial, ``IntrinsicStock]
     extraCouplings := rootedDecisionCouplings } : ModuleAuditConfig).withTransfers wave14RootedDecisionTransfers
