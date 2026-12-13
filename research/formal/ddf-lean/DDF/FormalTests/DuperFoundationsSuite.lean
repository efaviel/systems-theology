import Duper
import DDF.Foundations
import DDF.Reality.TimeCausationAndPersistence
import Mathlib.Data.Matrix.Mul
import Lean.Util.CollectAxioms

/-!
# Duper regression tests for the eight Foundations modules

The premises passed to the prover expose the relevant domain laws. The tests ask
it to recover consequences across those laws, including converses that require
positivity, independence, accessibility, or an available intervention.
-/

namespace DDF.FormalTests.DuperFoundationsSuite

open DDF.Foundations
open scoped BigOperators Topology

section Modal
open ModalAndOntology

/-- An equivalence frame can be recognized from the modal schemas T and 5 alone. -/
theorem equivalence_iff_T_and_five {W : Type*} (F : KripkeFrame W) :
    Equivalence F.access ↔
      (∀ P : Set W, F.box P ⊆ P) ∧ (∀ P : Set W, F.dia P ⊆ F.box (F.dia P)) := by
  duper [KripkeFrame.s5_iff F, KripkeFrame.validT_iff_refl F,
    KripkeFrame.valid5_iff_euclidean F] {preprocessing := no_preprocessing}

/-- On an equivalence class, reaching one world where a claim is necessary
is equivalent to its already being necessary here. -/
theorem possible_necessary_eq_necessary {W : Type*} (F : KripkeFrame W)
    (h : Equivalence F.access) (P : Set W) : F.dia (F.box P) = F.box P := by
  ext w
  change (∃ v, F.access w v ∧ ∀ z, F.access v z → z ∈ P) ↔
    ∀ z, F.access w z → z ∈ P
  have common (v z : W) (hv : F.access w v) (hz : F.access w z) : F.access v z :=
    h.trans (h.symm hv) hz
  constructor
  · rintro ⟨v, hv, necessary⟩ z hz
    duper [necessary z, common v z hv hz]
  · intro necessary
    exact ⟨w, h.refl w, necessary⟩

/-- The same singleton is possible everywhere and necessary nowhere in a
two-world S5 model. Both truth values are realized at named worlds. -/
theorem s5_contingent_singleton :
    ∃ (F : KripkeFrame Bool) (P : Set Bool), Equivalence F.access ∧
      false ∈ P ∧ true ∉ P ∧ (∀ w, w ∈ F.dia P) ∧ (∀ w, w ∉ F.box P) := by
  refine ⟨KripkeFrame.twoWorld, {false}, ?_⟩
  have edge (a b : Bool) : KripkeFrame.twoWorld.access a b := by trivial
  have yes := Set.mem_singleton false
  have no : true ∉ ({false} : Set Bool) := by decide
  have possible (w : Bool) : w ∈ KripkeFrame.twoWorld.dia {false} := ⟨false, edge w false, yes⟩
  have necessary (w : Bool) (h : w ∈ KripkeFrame.twoWorld.box {false}) := h true (edge w true)
  duper [KripkeFrame.twoWorld_equivalence, yes, no, possible, necessary]

end Modal

section Bayes
open ProbabilityAndBayesianInference

/-- Common later evidence preserves and reflects the ordering of two histories,
even when their earlier evidence contains a zero. -/
theorem common_evidence_cancels (p q : ℝ) (xs ys tail : List ℝ)
    (ht : ∀ b ∈ tail, 0 < b) :
    PosteriorOdds p (xs ++ tail) < PosteriorOdds q (ys ++ tail) ↔
      PosteriorOdds p xs < PosteriorOdds q ys := by
  duper [posteriorOdds_append p xs tail, posteriorOdds_append q ys tail,
    posteriorOdds_lt_iff_prior_lt (p := PosteriorOdds p xs) (q := PosteriorOdds q ys) ht]

/-- Holding the prefix and suffix fixed, the final odds strictly order the
intervening likelihood ratios. Only the common weights must be positive. -/
theorem intermediate_factor_order {p : ℝ} {xs tail : List ℝ} (a b : ℝ)
    (hp : 0 < p) (hx : ∀ c ∈ xs, 0 < c) (ht : ∀ c ∈ tail, 0 < c) :
    PosteriorOdds p ((xs ++ [a]) ++ tail) < PosteriorOdds p ((xs ++ [b]) ++ tail) ↔ a < b := by
  have single (z : ℝ) : PosteriorOdds p (xs ++ [z]) = PosteriorOdds p xs * z := by
    rw [posteriorOdds_append]
    simp [PosteriorOdds]
  duper [common_evidence_cancels p p (xs ++ [a]) (xs ++ [b]) tail ht, single a, single b,
    mul_lt_mul_iff_right₀ (a := PosteriorOdds p xs) (b := a) (c := b) (posteriorOdds_pos hp hx)]

/-- Every positive prior can reach odds of exactly two with a single pair of
complementary, strictly interior likelihoods. -/
theorem complementary_update_to_two (p : PositiveOdds) :
    ∃ a b : Likelihood, a.val < 1 ∧ b.val < 1 ∧ a.val + b.val = 1 ∧
      PosteriorOdds p.val [BayesFactor a b a.property.1.le b.property.1] = 2 := by
  let r : PositiveOdds := ⟨2 / p.val, div_pos (by norm_num) p.property⟩
  obtain ⟨a, b, ha, hb, hab, hratio⟩ := positive_ratio_realizable r
  refine ⟨a, b, ?_⟩
  have scale : PosteriorOdds p.val [r.val] = 2 := by
    simp [PosteriorOdds, r]
    field_simp [p.property.ne']
  duper [ha, hb, hab, hratio, scale]

end Bayes

section Coding
open InformationAndCoding

/-- A binary symmetric channel represented as a transition matrix. -/
noncomputable def channelMatrix (p : ℝ) : Matrix Bool Bool ℝ := Matrix.of (bscRow p)

/-- Cascaded independent flips identify a unique crossover rate. The
off-diagonal entry distinguishes every pair of candidate rates. -/
theorem cascade_rate_iff (p q r : ℝ) :
    channelMatrix p * channelMatrix q = channelMatrix r ↔ r = p + q - 2 * p * q := by
  have compose : channelMatrix p * channelMatrix q = channelMatrix (p + q - 2 * p * q) := by
    ext x y
    cases x <;> cases y <;> simp [channelMatrix, Matrix.mul_apply, bscRow] <;> ring
  have readRate (a : ℝ) : channelMatrix a false true = a := by simp [channelMatrix, bscRow]
  have identify (a b : ℝ) (h : channelMatrix a = channelMatrix b) : a = b := by
    duper [congrArg (fun M : Matrix Bool Bool ℝ => M false true) h, readRate a, readRate b]
  duper [compose, identify r (p + q - 2 * p * q)]

/-- One fair flip in the cascade erases all input information, for every
normalized source and every valid second channel. -/
theorem fair_stage_erases_information (q : Set.Icc (0 : ℝ) 1) (r : ℝ)
    (matrixEq : channelMatrix (1 / 2) * channelMatrix q = channelMatrix r)
    (p : Bool → ℝ) (hp : IsProbabilityOn Finset.univ p) :
    mutualInformation (bscJoint p r) = 0 := by
  have rate : (1 / 2 : ℝ) + q.val - 2 * (1 / 2) * q.val = 1 / 2 := by ring
  have bounds := mutualInformation_bscJoint_bounds hp (ε := 1 / 2) (by constructor <;> norm_num)
  have upper : mutualInformation (bscJoint p (1 / 2)) ≤ 0 := by
    simpa only [binaryEntropy_half, sub_self] using bounds.2
  duper [cascade_rate_iff (1 / 2) q r, matrixEq, rate, le_antisymm upper bounds.1]

/-- With the same decoder, two normalized channels have identical information
and output entropy but opposite probabilities of decoding correctly. -/
theorem decoding_error_unidentified :
    ∃ j k : Bool × Bool → ℝ, IsProbabilityOn Finset.univ j ∧ IsProbabilityOn Finset.univ k ∧
      mutualInformation j = mutualInformation k ∧
      entropy Finset.univ (secondMarginal j) = entropy Finset.univ (secondMarginal k) ∧
      1 - agreementMass id j = 0 ∧ 1 - agreementMass id k = 1 := by
  obtain ⟨j, k, hj, hk, sj, sk, aj, ak⟩ := fair_bscJoint_agreement_collision
  obtain ⟨ej, ij⟩ := Prod.mk.inj sj
  obtain ⟨ek, ik⟩ := Prod.mk.inj sk
  refine ⟨j, k, hj, hk, ?_, ?_, ?_, ?_⟩
  · duper [ij, ik] {preprocessing := no_preprocessing}
  · duper [ej, ek] {preprocessing := no_preprocessing}
  · rw [aj, sub_self]
  · rw [ak, sub_zero]

end Coding

section Dynamics
open DynamicalSystemsAndControl Filter Set

/-- The ODE on the nonnegative half-line determines the limit even if the
trajectory has completely different dynamics at negative times. -/
theorem half_line_relaxation_limit {x : ℝ → ℝ} {k z : ℝ} (hk : 0 < k)
    (ode : ∀ t ∈ Ici 0, HasDerivWithinAt x (-k * (x t - z)) (Ici 0) t) :
    Tendsto x atTop (𝓝 z) := by
  have eqTail : x =ᶠ[atTop] relax k z (x 0) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => relax_unique_on ode ht
  duper [tendsto_congr' (l₂ := 𝓝 z) eqTail, tendsto_relax_atTop z (x 0) hk]

/-- The origin is the unique zero-field stationary point that fails to
minimize the Landau energy. The two wells give the other stationary points. -/
theorem stationary_nonminimum_iff (x : ℝ) :
    deriv (V 0) x = 0 ∧ ¬ IsMinOn (V 0) univ x ↔ x = 0 := by
  duper [critical_zero_field_iff x, zero_field_minimizer_iff x,
    show (0 : ℝ) ≠ -1 by norm_num, zero_ne_one (α := ℝ)]

/-- A nonzero complex amplitude with real exponential damping approaches
zero while avoiding it at every finite time. -/
theorem damped_amplitude {A : ℂ} {k : ℝ} (hA : A ≠ 0) (hk : 0 < k) :
    let x := fun t : ℝ => A * (decay 1 k t : ℂ)
    Tendsto x atTop (𝓝 0) ∧ ∀ t, x t ≠ 0 := by
  dsimp only
  have realLimit := tendsto_decay_atTop 1 hk
  have complexLimit := (Complex.continuous_ofReal.tendsto 0).comp realLimit
  have scaled : Tendsto (fun t => A * (decay 1 k t : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using complexLimit.const_mul A
  have finite (t : ℝ) : (decay 1 k t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (decay_pos zero_lt_one k t).ne'
  duper [scaled, finite, fun (z : ℂ) (hz : z ≠ 0) => mul_ne_zero hA hz]

end Dynamics

section Causality
open CausalGraphsAndProvenance CategoryTheory

/-- A one-rule revision that changes a distinct occurrence rules out any return
arrow in the history category. Its clock would have to run backwards. -/
theorem changed_occurrence_has_no_return {S α : Type*} (G : RankedDAG S)
    (a b : G.toCausalHistory.Occurrence) (before after : ∀ v, G.Rule α v)
    (locality : ∀ v, v ≠ a.stage → before v = after v) (apart : a.stage ≠ b.stage)
    (diff : G.evaluate before b.stage ≠ G.evaluate after b.stage) :
    ¬ Nonempty (b ⟶ a) := by
  have reach := G.blastRadius_sound before after a.stage locality b.stage diff
  have forward := (G.pos_iff_reach_ne a.stage b.stage).2 ⟨reach, apart⟩
  rintro ⟨back⟩
  have clock : G.rank b.stage ≤ G.rank a.stage := leOfHom (G.toCausalHistory.clockFunctor.map back)
  duper [G.rank_lt_of_path forward, Nat.not_lt_of_ge clock]

/-- A supported cone is the intersection of all forward-closed Boolean cones
through the root. This characterization allows infinite graphs. -/
theorem supported_cone_is_least {S : Type*} (G : RankedDAG S) (root b : S) (s : S → Bool)
    (closed : G.ClosedCone root s)
    (support : ∀ v, s v = true → v ≠ root → ∃ u, s u = true ∧ G.edges u v) :
    s b = true ↔ ∀ t, G.ClosedCone root t → t b = true := by
  have contains (t : S → Bool) (h : G.ClosedCone root t) (path : G.Reach root b) :
      t b = true := h.2.mem_of_path h.1 path
  duper [G.exactCone_of_supported closed support b, contains, closed]
    {preprocessing := no_preprocessing}

/-- Even a graph with an edge has a closed cone that overestimates reachability.
Marking both vertices from the terminal vertex gives a false positive. -/
theorem closed_cone_false_positive :
    ∃ (G : RankedDAG Bool) (s : Bool → Bool), G.edges false true ∧
      G.ClosedCone true s ∧ s false = true ∧ ¬ G.Reach true false := by
  let G : RankedDAG Bool :=
    { edges := fun u v => u = false ∧ v = true
      rank := fun v => if v then 1 else 0
      rank_lt := by rintro _ _ ⟨rfl, rfl⟩; decide }
  let s : Bool → Bool := fun _ => true
  refine ⟨G, s, ?_⟩
  have edge : G.edges false true := ⟨rfl, rfl⟩
  have closed : G.ClosedCone true s := ⟨rfl, fun _ _ _ _ => rfl⟩
  have blocked : ¬ G.Pos true false := G.toCausalHistory.no_return (.single edge)
  duper [edge, closed, show s false = true from rfl, blocked,
    G.pos_iff_reach_ne true false, show true ≠ false by decide]

end Causality

section Allocation
open ResourceAllocationAndFairness

/-- With nonnegative claims and costs, a budget is infeasible precisely when
every plan within it underfunds some claimant. -/
theorem infeasible_iff_every_plan_misses {ι : Type*} (s : Finset ι)
    (claim fee : ι → ℝ) (budget : ℝ) (hc : FloorOn s 0 claim) (hf : FloorOn s 0 fee) :
    ¬ BudgetFeasible s claim fee budget ↔ ∀ spend : ι → ℝ, (∑ i ∈ s, spend i) ≤ budget →
      ∃ i ∈ s, spend i < claim i + fee i := by
  have frontier := budgetFeasible_iff s claim fee budget
  constructor
  · intro unavailable spend within
    have costly : budget < (∑ i ∈ s, claim i) + ∑ i ∈ s, fee i := by
      duper [frontier, hc, hf, unavailable,
        not_le (a := (∑ i ∈ s, claim i) + ∑ i ∈ s, fee i) (b := budget)]
    exact exists_underfunded_of_budget_lt s claim fee spend costly within
  · intro misses funded
    obtain ⟨_, _, spend, _, covers, within⟩ := funded
    obtain ⟨i, hi, short⟩ := misses spend within
    duper [short, (covers i hi).not_gt]

/-- At the exact aggregate minimum, every component of a covering plan is
forced. The result also permits signed ledger entries. -/
theorem tight_budget_rigid {ι : Type*} (s : Finset ι) (claim fee spend : ι → ℝ)
    (covers : ∀ i ∈ s, claim i + fee i ≤ spend i)
    (tight : (∑ i ∈ s, spend i) ≤ (∑ i ∈ s, claim i) + ∑ i ∈ s, fee i) :
    ∀ i ∈ s, spend i = claim i + fee i := by
  have forward := Finset.sum_le_sum covers
  have reverse : (∑ i ∈ s, spend i) ≤ ∑ i ∈ s, (claim i + fee i) := by
    simpa only [Finset.sum_add_distrib] using tight
  have rigid := Finset.sum_eq_sum_iff_of_le covers
  duper [rigid, le_antisymm forward reverse]

/-- Spending the exact feasible budget with nonnegative transfers can still
leave one of two recipients below any prescribed positive floor. -/
theorem balanced_total_can_miss_floor (c : ℝ) (hc : 0 < c) :
    ∃ spend : Bool → ℝ, FloorOn Finset.univ 0 spend ∧
      BudgetFeasible (Finset.univ : Finset Bool) (fun _ => c) (fun _ => 0) (2 * c) ∧
      (∑ b, spend b) = 2 * c ∧ ¬ FloorOn Finset.univ c spend := by
  let spend (b : Bool) := if b then 2 * c else 0
  refine ⟨spend, ?_⟩
  have nonneg : FloorOn Finset.univ 0 spend := by
    intro b _
    cases b <;> simp [spend, hc.le]
  have feasible := budgetFeasible_at_minimum (s := (Finset.univ : Finset Bool))
    (obligation := fun _ => c) (friction := fun _ => (0 : ℝ))
    (fun _ _ => hc.le) (fun _ _ => le_rfl)
  have cost : (∑ _ : Bool, c) + (∑ _ : Bool, (0 : ℝ)) = 2 * c := by simp [two_mul]
  have total : (∑ b, spend b) = 2 * c := by simp [spend]
  have unpaid (h : FloorOn Finset.univ c spend) : c ≤ 0 := h false (Finset.mem_univ _)
  refine ⟨nonneg, cost ▸ feasible, total, ?_⟩
  duper [unpaid, show ¬ c ≤ 0 from hc.not_ge]

end Allocation

section Agency
open AgencyChoiceAndIncentives

/-- Both players optimize, and the investigator optimizes after each possible
intervention, including policies the principal does not choose. -/
def reviewEquilibrium {A : Type*} (R : Review A) (credit effort reprisal cost liability : ℝ)
    (a : R.Policy) (r : R.Policy → Review.Filing) : Prop :=
  (∀ b, IsMaxOn (R.investigatorPayoff credit effort reprisal b) Set.univ (r b)) ∧
    IsMaxOn (fun b => R.principalPayoff (fun p => if p.isSome then -cost else 0) liability b r)
      Set.univ a

/-- Backward induction identifies the entire equilibrium set when the
investigator faces a credible threat and the principal saves on liability. -/
theorem review_equilibrium_iff {A : Type*} (R : Review A) (available : R.controls)
    {credit effort reprisal cost liability : ℝ} (he : 0 < effort) (hc : effort < credit)
    (hr : credit < effort + reprisal) (hn : cost < liability) (a : R.Policy)
    (r : R.Policy → Review.Filing) :
    reviewEquilibrium R credit effort reprisal cost liability a r ↔
      r = R.fileUnlessControlled ∧ a.isSome = true := by
  unfold reviewEquilibrium
  have response := R.optimal_response_iff he hc hr r
  have policy := R.optimal_costly_intervention_iff available hn a
  dsimp only at policy
  constructor
  · rintro ⟨best, principal⟩
    obtain rfl := response.mp best
    refine ⟨rfl, ?_⟩
    duper [principal, policy] {preprocessing := no_preprocessing}
  · rintro ⟨rfl, intervention⟩
    exact ⟨response.mpr rfl, policy.mpr intervention⟩

/-- In this recused two-actor game, distinct budget and evidence interventions
are equilibria with the same response, although standing aside is suboptimal. -/
theorem distinct_suppressing_equilibria :
    ∃ (R : Review Bool) (a b : R.Policy) (r : R.Policy → Review.Filing), a ≠ b ∧
      reviewEquilibrium R 2 1 2 1 2 a r ∧ reviewEquilibrium R 2 1 2 1 2 b r ∧
      ¬ reviewEquilibrium R 2 1 2 1 2 none r ∧
      R.recorded a (r a) = false ∧ R.recorded b (r b) = false := by
  let R : Review Bool := ⟨false, true, by decide, fun _ _ => Set.univ⟩
  let c : R.controls := ⟨Lever.budget, Set.mem_univ _⟩
  let d : R.controls := ⟨Lever.evidence, Set.mem_univ _⟩
  let r := R.fileUnlessControlled
  refine ⟨R, some c, some d, r, ?_⟩
  have characterize (a : R.Policy) := review_equilibrium_iff R c (credit := 2) (effort := 1)
    (reprisal := 2) (cost := 1) (liability := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) a r
  have apart (h : (some c : R.Policy) = some d) : False := by
    cases (show Lever.budget = Lever.evidence from congrArg Subtype.val (Option.some.inj h))
  have intervention (a : R.Policy) :
      reviewEquilibrium R 2 1 2 1 2 a r ↔ a.isSome = true := by
    duper [characterize a, show r = R.fileUnlessControlled from rfl] {preprocessing := no_preprocessing}
  exact ⟨apart, (intervention _).2 rfl, (intervention _).2 rfl,
    fun h => Bool.noConfusion ((intervention none).1 h), rfl, rfl⟩

/-- At break-even the same optimal response supports two equilibrium records.
The principal pays the same amount in liability or in intervention costs. -/
theorem break_even_records_disagree {A : Type*} (R : Review A) (c : R.controls)
    {credit effort reprisal cost : ℝ} (he : 0 < effort) (hc : effort < credit)
    (hr : credit < effort + reprisal) :
    ∃ r : R.Policy → Review.Filing, reviewEquilibrium R credit effort reprisal cost cost none r ∧
      reviewEquilibrium R credit effort reprisal cost cost (some c) r ∧
      R.recorded none (r none) ≠ R.recorded (some c) (r (some c)) := by
  let r := R.fileUnlessControlled
  refine ⟨r, ?_⟩
  let payoff := fun b => R.principalPayoff (fun p => if p.isSome then -cost else 0) cost b r
  have constant (b : R.Policy) : payoff b = -cost := by
    cases b <;> simp [payoff, r, Review.principalPayoff, Review.recorded, Review.fileUnlessControlled,
      Review.recordOpen]
  have optimal (a : R.Policy) : IsMaxOn payoff Set.univ a :=
    isMaxOn_iff.mpr fun b _ => le_of_eq ((constant b).trans (constant a).symm)
  have response := (R.optimal_response_iff he hc hr r).2 rfl
  have disagree : R.recorded none (r none) ≠ R.recorded (some c) (r (some c)) :=
    show true ≠ false by decide
  change (_ ∧ IsMaxOn payoff Set.univ none) ∧ (_ ∧ IsMaxOn payoff Set.univ (some c)) ∧ _
  duper [response, optimal none, optimal (some c), disagree] {preprocessing := no_preprocessing}

end Agency

section Power
open StatisticalPowerAndEvidence MeasureTheory ProbabilityTheory

/-- For the same rejection region, coordinatewise null budgets bound size.
Independence under the alternative makes power exceed the individual power. -/
theorem size_and_power_of_union {Ω ι : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Finset ι) (reject : ι → Set Ω)
    (hm : ∀ i ∈ s, MeasurableSet (reject i)) (budget : ι → ℝ) {α β : ℝ}
    (hb : ∀ i ∈ s, μ.real (reject i) ≤ budget i) (hs : ∑ i ∈ s, budget i ≤ α)
    (indep : iIndepSet reject ν) (hβ : ∀ i ∈ s, ν.real (reject i) = β)
    (h₀ : 0 < β) (h₁ : β < 1) (hk : 2 ≤ s.card) (gap : α ≤ β) :
    μ.real (⋃ i ∈ s, reject i) ≤ α ∧ β < ν.real (⋃ i ∈ s, reject i) ∧
      μ.real (⋃ i ∈ s, reject i) < ν.real (⋃ i ∈ s, reject i) := by
  have size := prob_any_rejection_le_of_sum_le s hb hs
  have power := lt_prob_any_rejection indep hm hβ h₀ h₁ hk
  refine ⟨size, power, ?_⟩
  generalize μ.real (⋃ i ∈ s, reject i) = x at size ⊢
  generalize ν.real (⋃ i ∈ s, reject i) = y at power ⊢
  duper [size, power, gap, @le_trans ℝ _ x α β, @lt_of_le_of_lt ℝ _ x β y]

/-- For a nonempty battery of independent tests, the combined rule ranks two
laws by power exactly as a single coordinate does, including boundary rates. -/
theorem independent_power_order {Ω ι : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Finset ι) (hs : s.Nonempty)
    (reject : ι → Set Ω) (hm : ∀ i ∈ s, MeasurableSet (reject i))
    (hμ : iIndepSet reject μ) (hν : iIndepSet reject ν) (p q : Set.Icc (0 : ℝ) 1)
    (hp : ∀ i ∈ s, μ.real (reject i) = p) (hq : ∀ i ∈ s, ν.real (reject i) = q) :
    μ.real (⋃ i ∈ s, reject i) < ν.real (⋃ i ∈ s, reject i) ↔ p.val < q.val := by
  have mono : StrictMono (fun a : Set.Icc (0 : ℝ) 1 => familyWiseError a s.card) := by
    intro a b hab
    apply sub_lt_sub_left
    exact pow_lt_pow_left₀ (sub_lt_sub_left (show a.val < b.val from hab) 1)
      (sub_nonneg.mpr b.property.2) hs.card_pos.ne'
  have ordering : familyWiseError p s.card < familyWiseError q s.card ↔ p.val < q.val :=
    mono.lt_iff_lt
  have left := prob_any_rejection_eq_familyWiseError s hμ hm hp
  have right := prob_any_rejection_eq_familyWiseError s hν hm hq
  generalize μ.real (⋃ i ∈ s, reject i) = x at left ⊢
  generalize ν.real (⋃ i ∈ s, reject i) = y at right ⊢
  duper [left, right, ordering] {preprocessing := no_preprocessing}

/-- Repeating precisely the same fair-coin rejection event twice leaves its
probability at one half. The independent prediction strictly overstates it. -/
theorem duplicate_test_countermodel :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (reject : Bool → Set Bool),
      (∀ i, MeasurableSet (reject i) ∧ μ.real (reject i) = 1 / 2) ∧
      μ.real (⋃ i, reject i) = 1 / 2 ∧
      μ.real (⋃ i, reject i) < familyWiseError (1 / 2) 2 ∧ ¬ iIndepSet reject μ := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ := bernoulliMeasure true false p
  let reject := fun _ : Bool => ({true} : Set Bool)
  have hm (i : Bool) : MeasurableSet (reject i) := measurableSet_singleton _
  have mass (i : Bool) : μ.real (reject i) = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (hm i) rfl (by decide)
  have unionEq : (⋃ i, reject i) = reject true := by simp [reject]
  have strict := lt_familyWiseError (α := 1 / 2) (k := 2) (by norm_num) (by norm_num) (by decide)
  have prediction (indep : iIndepSet reject μ) :
      μ.real (⋃ i, reject i) = familyWiseError (1 / 2) 2 := by
    simpa using prob_any_rejection_eq_familyWiseError Finset.univ indep
      (fun i _ => hm i) (fun i _ => mass i)
  refine ⟨μ, inferInstance, reject, ?_⟩
  have actual : μ.real (⋃ i, reject i) = 1 / 2 := (congrArg μ.real unionEq).trans (mass true)
  refine ⟨fun i => ⟨hm i, mass i⟩, actual, actual.trans_lt strict, ?_⟩
  intro indep
  have predicted := prediction indep
  generalize μ.real (⋃ i, reject i) = x at actual predicted
  have incompatible := strict.ne
  duper [actual, predicted, incompatible] {preprocessing := no_preprocessing}

end Power

/-! Check the transitive dependencies of the suite during ordinary elaboration. -/
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let suite := `DDF.FormalTests.DuperFoundationsSuite
  let mut tests : Nat := 0
  for (name, decl) in (← Lean.getEnv).constants.map₂.toList do
    if suite.isPrefixOf name then
      let unexpected := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "{name} depends on {unexpected}"
      if name.getPrefix == suite && decl.isTheorem then
        tests := tests + 1
  unless tests ≥ 20 do throwError "Only {tests} suite theorems found"
  Lean.logInfo m!"Checked the axiom closure of {tests} suite theorems."

end DDF.FormalTests.DuperFoundationsSuite
