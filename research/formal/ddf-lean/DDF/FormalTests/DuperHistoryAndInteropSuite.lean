import Duper
import DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery
import DDF.History
import DDF.Interop
import Lean.Util.CollectAxioms

/-!
# Consequence tests for historical inference and mathematical interoperability

The historical tests track which observations survive a change of sampling law,
dating scheme, transmission graph, or population summary. The interop tests use
the same observables on both sides of a comparison, including singular measures,
off-path play, and observations made before an intervention.
-/

namespace DDF.FormalTests.DuperHistoryAndInteropSuite

open DDF.History DDF.Interop
open DDF.Foundations.InformationAndCoding

noncomputable section

section Testimony

open HistoricalInferenceAndBayesianTestimony AlgorithmicInformationAndMDL

/-- A unanimous panel can be more likely under copying while giving a smaller
Bayes factor there. Both comparisons concern exactly the same transcript. -/
theorem unanimity_reverses_likelihood_and_factor (p : unitInterval)
    (better : 1 / 2 < p.val) (interior : p.val < 1) {k : ℕ} (panel : 1 < k) :
    ∃ support : 0 < (literaryLaw (unitInterval.symm p) k).real (allAffirm k),
      (interviewLaw p k).real (allAffirm k) < (literaryLaw p k).real (allAffirm k) ∧
      protocolFactor literaryLaw p k support <
        protocolFactor interviewLaw p k (interview_support p interior k) := by
  obtain ⟨support, _, comparison⟩ :=
    group_claim_vs_interviews p better interior (Nat.zero_lt_of_lt panel)
  have positive : 0 < p.val := lt_trans (by norm_num) better
  have likelihood := literary_vs_eyewitness p positive interior panel
  exact ⟨support, by duper [likelihood, comparison, panel]⟩

/-- For one original and n further affirmations, an extra code cost for the
copying mechanism is justified precisely at this multiplicative threshold. -/
theorem copying_mdl_threshold (p : unitInterval) (positive : 0 < p.val) (k extra n : ℕ) :
    mdl (k + extra) (idealLength ((literaryLaw p (n + 1)).real (allAffirm (n + 1)))) <
        mdl k (idealLength ((interviewLaw p (n + 1)).real (allAffirm (n + 1)))) ↔
      (2 : ℝ) ^ extra * p.val ^ n < 1 := by
  have copied : (literaryLaw p (n + 1)).real (allAffirm (n + 1)) = p.val :=
    (literary_likelihood p Finset.univ).trans (ite_eq_left Finset.univ_nonempty)
  rw [copied, interview_likelihood,
    exact_bit_penalty_threshold k extra positive (pow_pos positive _),
    lt_div_iff₀ (pow_pos positive _), pow_succ, ← mul_assoc]
  have cancel := mul_lt_mul_iff_left₀ (b := (2 : ℝ) ^ extra * p.val ^ n) (c := 1) positive
  duper [cancel, one_mul p.val]

end Testimony

section Stratigraphy

open ArchaeologyChronologyAndStratigraphy

/-- On a finite site with consistent individual windows, infeasibility has a
two-deposit certificate. The endpoints can be several contacts apart. -/
theorem infeasible_iff_blocked_path {D : Type*} [Finite D] (H : HarrisMatrix D)
    (w : D → DateWindow) (localBounds : ∀ x, (w x).tpq ≤ (w x).taq) :
    (¬ ∃ date, Chronology H date ∧ ∀ x, date x ∈ (w x).dates) ↔
      ∃ a b, H.Pos a b ∧ ¬ ∃ s ∈ (w a).dates, ∃ t ∈ (w b).dates, s < t := by
  rw [finite_chronology_iff, and_iff_right localBounds]
  have pair (a b : D) :
      (∃ s ∈ (w a).dates, ∃ t ∈ (w b).dates, s < t) ↔ (w a).tpq < (w b).taq := by
    rw [DateWindow.ordered_pair_iff]
    duper [localBounds a, localBounds b]
  simp only [not_forall, exists_prop, pair]

end Stratigraphy

section Manuscripts

open CanonFormationAndTextualTransmission DDF.Foundations.CausalGraphsAndProvenance

/-- Two indicative errors with overlapping carriers and a private carrier
each exclude every single-parent stemma on their transmission graph. -/
theorem crossing_carriers_exclude_stemma {W : Type*} {G : RankedDAG W}
    (e f : ConjunctiveError G) {common left right : W}
    (both : e.carries common = true ∧ f.carries common = true)
    (leftOnly : e.carries left = true ∧ f.carries left ≠ true)
    (rightOnly : f.carries right = true ∧ e.carries right ≠ true) :
    ¬ Nonempty (Stemma G) := by
  rintro ⟨tree⟩
  have alternatives := tree.comparable ((e.carries_iff common).mp both.1)
    ((f.carries_iff common).mp both.2)
  have propagate (a b : ConjunctiveError G) (w : W) (h : G.Reach a.origin b.origin)
      (carried : b.carries w = true) : a.carries w = true :=
    (a.carries_iff w).mpr (h.trans ((b.carries_iff w).mp carried))
  duper [alternatives, propagate e f right, propagate f e left, leftOnly, rightOnly]

end Manuscripts

section Census

open GenealogyDemographyAndHumanOrigins.Demography

/-- A predictor fed only harmonic effective size incurs at least a quarter
unit of absolute error on one of two explicit two-generation censuses. -/
theorem census_mean_prediction_error (predict : ℝ → ℝ) :
    ∃ W : Window 2, W.effectiveSize = 4 ∧
      (W.census = ![4, 4] ∨ W.census = ![3, 6]) ∧
      1 / 4 ≤ |predict W.effectiveSize - W.arithmeticMean| := by
  obtain ⟨A, B, censusA, censusB, sizeA, sizeB, _, _⟩ :=
    effectiveSize_does_not_identify_census
  have meanA : A.arithmeticMean = 4 := by
    norm_num [Window.arithmeticMean, censusA, Fin.sum_univ_two]
  have meanB : B.arithmeticMean = 9 / 2 := by
    norm_num [Window.arithmeticMean, censusB, Fin.sum_univ_two]
  have gap : 1 / 4 ≤ |predict 4 - 4| ∨ 1 / 4 ≤ |predict 4 - 9 / 2| := by
    by_cases low : predict 4 ≤ 17 / 4
    · right
      rw [abs_of_nonpos (by linarith : predict 4 - 9 / 2 ≤ 0)]
      linarith
    · left
      rw [abs_of_nonneg (by linarith : 0 ≤ predict 4 - 4)]
      linarith
  rcases gap with low | high
  · exact ⟨A, by duper [sizeA, meanA, censusA, low]⟩
  · exact ⟨B, by duper [sizeA, sizeB, meanB, censusB, high]⟩

end Census

section InformationLoss

open MathlibKLDataProcessing Finset

/-- Equality at the ends of a pair of stochastic channels forces equality
at both stages, even when the initial extended KL divergence is infinite. -/
theorem cascade_kl_equality_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {p q : A → ℝ} (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    {r : A → B → ℝ} {s : B → C → ℝ} (hr : ∀ a, IsProbabilityOn univ (r a))
    (hs : ∀ b, IsProbabilityOn univ (s b)) :
    let p₁ := outputMass_isProbabilityOn hp hr
    let q₁ := outputMass_isProbabilityOn hq hr
    let last := extendedKL (outputMass_isProbabilityOn p₁ hs) (outputMass_isProbabilityOn q₁ hs)
    last = extendedKL hp hq ↔ last = extendedKL p₁ q₁ ∧ extendedKL p₁ q₁ = extendedKL hp hq := by
  intro p₁ q₁ last
  have first := extendedKL_outputMass_le hp hq hr
  have second : last ≤ extendedKL p₁ q₁ := extendedKL_outputMass_le p₁ q₁ hs
  have sandwich (a b : ENNReal) : a ≤ b → b ≤ a → a = b := le_antisymm
  duper [first, second, sandwich]

open DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery in
/-- For a reference law with full input support, the cascade preserves finite
KL exactly when one stochastic decoder recovers both inputs from its output. -/
theorem cascade_finite_kl_iff_common_decoder {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {p q : A → ℝ} (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (full : ∀ a, 0 < q a) {r : A → B → ℝ} {s : B → C → ℝ}
    (hr : ∀ a, IsProbabilityOn univ (r a)) (hs : ∀ b, IsProbabilityOn univ (s b)) :
    let p₂ := outputMass (outputMass p r) s
    let q₂ := outputMass (outputMass q r) s
    klDivergence univ p q = klDivergence univ p₂ q₂ ↔
      ∃ back : C → A → ℝ, (∀ c, IsProbabilityOn univ (back c)) ∧
        outputMass p₂ back = p ∧ outputMass q₂ back = q := by
  dsimp only
  let rows (a : A) := outputMass (r a) s
  have law (a : A) : IsProbabilityOn univ (rows a) := outputMass_isProbabilityOn (hr a) hs
  have compose (u : A → ℝ) : outputMass (outputMass u r) s = outputMass u rows := by
    funext c
    change (∑ b, (∑ a, u a * r a b) * s b c) = ∑ a, u a * ∑ b, r a b * s b c
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [compose p, compose q]
  constructor
  · intro equal
    have nats : kl p q = kl (outputMass p rows) (outputMass q rows) :=
      (div_left_inj₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp equal
    exact ⟨petz q rows, petz_isChannel hq law,
      (petz_exact_recovery_iff hq full law hp).mp nats, recover_prior hq law⟩
  · rintro ⟨back, decoder, recoverP, recoverQ⟩
    have support : SupportIncluded univ p q := fun a _ _ => full a
    have forward := klDivergence_outputMass_le hp hq law support
    have reverse := klDivergence_outputMass_le (outputMass_isProbabilityOn hp law)
      (outputMass_isProbabilityOn hq law) decoder (outputMass_supportIncluded hp hq law support)
    rw [recoverP, recoverQ] at reverse
    exact le_antisymm reverse forward

/-- No real-valued decoder table can simultaneously recover the point source and
the fair source after the channel that always emits the true bit. -/
theorem erasure_has_no_common_decoder :
    ¬ ∃ back : Bool → Bool → ℝ,
      outputMass (outputMass trueBit (fun _ : Bool => trueBit)) back = trueBit ∧
      outputMass (outputMass fairBit (fun _ : Bool => trueBit)) back = fairBit := by
  rintro ⟨back, point, fair⟩
  rw [outputMass_const trueBit_isProbabilityOn] at point
  rw [outputMass_const fairBit_isProbabilityOn] at fair
  have collision := congrFun (point.symm.trans fair) false
  norm_num [trueBit, deterministicRows, fairBit] at collision

end InformationLoss

section ModalModels

open BenzmuellerModalUltrafilter HigherOrderModalLogicQuantifiers

/-- Two finite-domain positivity fibers coincide exactly when they share
a Godlike individual. Local generators may otherwise depend on the world. -/
theorem same_fiber_iff_common_generator {W E : Type*} [Finite E]
    (P : PositivityFilter W E) (ultra : P.IsModalUltrafilter) (u v : W) :
    P.fiber u = P.fiber v ↔ ∃ g, P.Godlike u g ∧ P.Godlike v g := by
  have point (w : W) (g : E) : P.Godlike w g ↔ P.fiber w = pure g :=
    (P.godlike_iff_generatesAt ultra w g).trans (P.generatesAt_iff_fiber_eq_pure w g)
  obtain ⟨g, god, _⟩ := P.existsUnique_godlike_of_finite ultra u
  constructor
  · intro same
    exact ⟨g, by duper [same, god, point u g, point v g]⟩
  · rintro ⟨a, hu, hv⟩
    duper [hu, hv, point u a, point v a]

/-- Full rigidity identifies the endpoints of every edge. Each actualist
Barcan schema then compares the same population at both ends. -/
theorem rigid_positivity_implies_both_barcan {W D E : Type*} (M : VaryingDomainFrame W D)
    (P : PositivityFilter W E) (ultra : P.IsModalUltrafilter)
    (rigid : PositivityRigid M.toKripkeFrame P) :
    (∀ u v, M.access u v → u = v) ∧ M.BarcanValid ∧ M.ConverseBarcanValid := by
  have diagonal := (positivity_rigid_iff_access_le_eq M.toKripkeFrame P ultra).mp rigid
  exact ⟨diagonal, M.both_valid_iff.mpr fun u v edge => congrArg M.existsAt (diagonal u v edge)⟩

/-- Persistence of presence and absence is exactly what both schemata require
of the individual domains along accessible edges. -/
theorem existence_persistence_iff_both_barcan {W D : Type*} (M : VaryingDomainFrame W D) :
    (∀ d, M.existence d ⊆ M.box (M.existence d) ∧
      (M.existence d)ᶜ ⊆ M.box (M.existence d)ᶜ) ↔ M.BarcanValid ∧ M.ConverseBarcanValid := by
  rw [M.both_valid_iff]
  constructor
  · intro persists u v edge
    ext d
    exact ⟨fun hu => (persists d).1 hu v edge,
      fun hv => by_contra fun hu => (persists d).2 hu v edge hv⟩
  · intro domains d
    constructor
    · intro u hu v edge
      exact (domains edge).le hu
    · intro u hu v edge hv
      exact hu ((domains edge).ge hv)

/-- Across the edge from false to true, one individual stays present and one
stays absent. Both schemata hold while full rigidity fails. -/
theorem constant_population_separates_barcan_from_rigidity :
    ∃ (M : VaryingDomainFrame Bool Bool) (P : PositivityFilter Bool Bool),
      P.IsPrincipalModalUltrafilter true ∧ M.access false true ∧
      (∀ w, M.existsAt w = {true}) ∧ M.BarcanValid ∧ M.ConverseBarcanValid ∧
      ¬ PositivityRigid M.toKripkeFrame P := by
  let M := VaryingDomainFrame.constant Countermodels.stages ({true} : Set Bool)
  let P : PositivityFilter Bool Bool := PositivityFilter.principal true
  have principal := PositivityFilter.principal_isPrincipalModalUltrafilter (W := Bool) true
  have barcan := (existence_persistence_iff_both_barcan M).mp
    fun _ => ⟨fun _ h _ _ => h, fun _ h _ _ => h⟩
  have edge : M.access false true := Or.inr ⟨rfl, rfl⟩
  have diagonal := positivity_rigid_iff_access_le_eq M.toKripkeFrame P principal.1
  refine ⟨M, P, principal, edge, fun _ => rfl, barcan.1, barcan.2, ?_⟩
  intro rigid
  duper [diagonal.mp rigid false true edge, Bool.false_ne_true]

end ModalModels

section Capacity

open FanoAndChannelCapacity

/-- Cascading two imperfect subcritical binary channels gives an attainable
sharp Fano bound with strictly less mutual information than either capacity. -/
theorem sharp_fano_after_cascade {p q : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2))
    (hq : q ∈ Set.Ioo 0 (1 / 2)) :
    ∃ j : Source (Bool × Bool),
      j.mass = channelJoint fairBit (fun x y => (bscMatrix p * bscMatrix q) x y) ∧
      decodingError id j.mass = cascadeNoise p q ∧
      conditionalEntropy j.mass = binaryEntropy (cascadeNoise p q) ∧
      mutualInformation j.mass = bscCapacity (cascadeNoise p q) ∧
      mutualInformation j.mass < bscCapacity p ∧ mutualInformation j.mass < bscCapacity q := by
  have above := (max_lt_iff.mp (max_lt_cascadeNoise hp hq)).1
  have below := cascadeNoise_lt_half hp.2 hq.2
  have rate : cascadeNoise p q ∈ Set.Icc 0 1 := ⟨(hp.1.trans above).le, by linarith⟩
  let j := bscLaw (Source.ofMass fairBit fairBit_isProbabilityOn) ⟨cascadeNoise p q, rate⟩
  have mass : j.mass = bscJoint fairBit (cascadeNoise p q) := by simp [j]
  have attains : mutualInformation j.mass = bscCapacity (cascadeNoise p q) := by
    rw [mass, mutualInformation_fair_bscJoint, bscCapacity_eq rate]
  have loss := lt_min_iff.mp (bscCapacity_cascade_lt_min hp hq)
  refine ⟨j, ?_, ?_, ?_, attains, attains.trans_lt loss.1, attains.trans_lt loss.2⟩
  · rw [bscMatrix_mul]
    exact mass
  · simp [mass, decodingError, agreementMass_fair_bscJoint]
  · rw [mass, conditionalEntropy_fair_bscJoint]

end Capacity

section SequentialGames

open SubgamePerfectInstitutionGames

/-- A single backward-induction profile deters every strict unilateral gain
at every history, including histories outside the realized play. -/
theorem backward_induction_prevents_subgame_gain {P X V : Type*} [LinearOrder V]
    (u : P → X → V) (g : GameTree P X) :
    ∃ s : Profile g, IsSPNE u g s ∧
      ∀ (h : GameTree P X) (path : History g h) (p : P) (t : Profile h),
        Unilateral p h (path.restrict s) t →
        ¬ u p (outcome h (path.restrict s)) < u p (outcome h t) := by
  let s := backwardInduction u g
  have perfect := backward_induction_is_spne u g
  refine ⟨s, perfect, ?_⟩
  intro h path p t dev
  have nash := (spne_iff_nash_at_every_history u g s).mp perfect h path
  have bounded := nash p t dev
  duper [bounded, not_lt_of_ge (α := V)]

open Whistleblowing

/-- With zero penalty, a Nash profile produces a safeguarded report that
cannot be the outcome of any subgame-perfect profile in the same game. -/
theorem safeguarded_nash_outside_perfect_outcomes :
    ∃ s : Profile inquiry, IsNash (utility 0) inquiry s ∧
      outcome inquiry s = .safeguarded ∧
      ∀ t, IsSPNE (utility 0) inquiry t → outcome inquiry t ≠ outcome inquiry s := by
  obtain ⟨nash, _, report⟩ := noncredible_appeal_supports_reporting
  refine ⟨threatPlan, nash, report, ?_⟩
  intro t perfect
  have unique := (spne_iff_silence_of_low_penalty (by norm_num : (0 : ℝ) < 1) t).mp perfect
  have silent : outcome inquiry silencePlan = .silent := rfl
  have distinct : Disposition.silent ≠ .safeguarded := by decide
  duper [unique, silent, report, distinct]

end SequentialGames

section Forecasts

open StochasticMartingaleEpistemics MeasureTheory

/-- Select any event at the monitoring date. The integrated revision between
two subsequent forecasts vanishes on that event, including when it is null. -/
theorem no_forecast_drift_on_earlier_event {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration (Fin (n + 1)) m)
    (H : Set Ω) (meas : MeasurableSet H) {i j k : Fin (n + 1)} (ij : i ≤ j) (ik : i ≤ k)
    {s : Set Ω} (known : MeasurableSet[ℱ i] s) :
    ∫ ω in s, beliefProcess μ ℱ H k ω - beliefProcess μ ℱ H j ω ∂μ = 0 := by
  have fair := (finite_horizon_beliefs μ ℱ H meas).1
  rw [integral_sub (fair.integrable k).integrableOn (fair.integrable j).integrableOn,
    sub_eq_zero]
  duper [finite_horizon_calibration μ ℱ H meas ij known,
    finite_horizon_calibration μ ℱ H meas ik known]

end Forecasts

section Dissipation

open ContinuousLyapunovDynamics

/-- At an interior time of a local gradient flow the chain rule gives the
energy derivative as the negative square of the slope. -/
theorem local_gradient_energy_deriv {h l r t : ℝ} {x : ℝ → ℝ}
    (flow : IsIntegralCurveOn x (fun _ y => -V' h y) (Set.Ioo l r)) (ht : t ∈ Set.Ioo l r) :
    deriv (fun s => V h (x s)) t = -(V' h (x t)) ^ 2 := by
  have velocity := (flow t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
  calc
    _ = V' h (x t) * -V' h (x t) := ((potential_hasDerivAt h (x t)).comp t velocity).deriv
    _ = _ := by ring

/-- Above the fold the energy dissipates strictly at precisely the local
flow points above the minimum. Every other initial state starts such a flow. -/
theorem supercritical_strict_dissipation {h : ℝ} (field : 4 < 27 * h ^ 2) :
    ∃ a, GradientFlow h (fun _ => a) ∧
      (∀ (x : ℝ → ℝ) (l r : ℝ), IsIntegralCurveOn x (fun _ y => -V' h y) (Set.Ioo l r) →
        ∀ t ∈ Set.Ioo l r, deriv (fun s => V h (x s)) t < 0 ↔ V h a < V h (x t)) ∧
      ∀ y ≠ a, ∃ (x : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ x 0 = y ∧
        IsIntegralCurveOn x (fun _ z => -V' h z) (Set.Ioo (-ε) ε) ∧
        deriv (fun s => V h (x s)) 0 < 0 := by
  obtain ⟨a, root, roots, _, minimum⟩ := supercritical_landscape field
  have test (x : ℝ → ℝ) (l r : ℝ)
      (flow : IsIntegralCurveOn x (fun _ z => -V' h z) (Set.Ioo l r)) (t) (ht : t ∈ Set.Ioo l r) :
      deriv (fun s => V h (x s)) t < 0 ↔ V h a < V h (x t) := by
    rw [local_gradient_energy_deriv flow ht, neg_lt_zero, sq_pos_iff, ne_eq, roots]
    exact ⟨minimum _, fun above eq => (ne_of_lt above) (congrArg (V h) eq.symm)⟩
  refine ⟨a, (stationary_flow_iff h a).mpr root, test, ?_⟩
  intro y hy
  have smooth : ContDiffAt ℝ 1 (fun z => -V' h z) y := by unfold V'; fun_prop
  obtain ⟨x, start, ε, positive, ode⟩ :=
    smooth.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at ode
  have flow : IsIntegralCurveOn x (fun _ z => -V' h z) (Set.Ioo (-ε) ε) :=
    fun t ht => (ode t ht).hasDerivWithinAt
  exact ⟨x, ε, positive, start, flow, (test x _ _ flow 0 ⟨neg_lt_zero.mpr positive, positive⟩).mpr
    (start ▸ minimum y hy)⟩

/-- At unit field a trajectory through zero has initial energy derivative
equal to negative one on a time interval containing zero. -/
theorem unit_field_local_dissipation :
    ∃ (x : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ x 0 = 0 ∧
      IsIntegralCurveOn x (fun _ y => -V' 1 y) (Set.Ioo (-ε) ε) ∧
      deriv (fun s => V 1 (x s)) 0 = -1 := by
  obtain ⟨a, stationary, _, startFlow⟩ := supercritical_strict_dissipation (h := 1) (by norm_num)
  have away : 0 ≠ a := by
    rintro rfl
    have root := (stationary_flow_iff 1 0).mp stationary
    norm_num [V'] at root
  obtain ⟨x, ε, positive, start, flow, _⟩ := startFlow 0 away
  refine ⟨x, ε, positive, start, flow, ?_⟩
  rw [local_gradient_energy_deriv flow ⟨neg_lt_zero.mpr positive, positive⟩, start]
  norm_num [V']

end Dissipation

section Interventions

open CausalDoCalculusAndIdentifiability

/-- If two observationally equal models disagree after surgery, each has a
positive-mass stratum with no observations of the specified treatment. -/
theorem discordant_risk_requires_missing_cells {A U E U' E' : Type*}
    [Fintype A] [Fintype U] [Fintype E] [Fintype U'] [Fintype E']
    (M : OrderedModel A U E) (N : OrderedModel A U' E')
    (same : ∀ z x y, M.joint z x y = N.joint z x y) (x y : A)
    (different : M.doRisk x y ≠ N.doRisk x y) :
    (∃ z, M.prior z ≠ 0 ∧ M.cell z x = 0) ∧ (∃ z, N.prior z ≠ 0 ∧ N.cell z x = 0) := by
  have reverse z t d := (same z t d).symm
  have noM : ¬ M.Overlap x := fun overlap => different (M.identifiable N same x y overlap)
  have noN : ¬ N.Overlap x := fun overlap => different (N.identifiable M reverse x y overlap).symm
  unfold OrderedModel.Overlap at noM noN
  duper [noM, noN]

open Examples

/-- Every finite ordered model with the Simpson table has the same positive
causal risk difference, despite the negative crude difference in that table. -/
theorem simpson_table_identifies_positive_effect {U E : Type*} [Fintype U] [Fintype E]
    (N : OrderedModel Bool U E) (same : ∀ z x y, simpson.joint z x y = N.joint z x y) :
    N.doRisk true true - N.doRisk false true = 1 / 4 ∧
      simpson.crude true true - simpson.crude false true = -(1 / 8) := by
  have treated := simpson.identifiable N same true true (simpson_overlap true)
  have control := simpson.identifiable N same false true (simpson_overlap false)
  have effects : 5 / 8 - 3 / 8 = (1 / 4 : ℝ) ∧ 7 / 16 - 9 / 16 = -(1 / 8 : ℝ) := by
    constructor <;> norm_num
  duper [treated, control, simpson_rates, effects]

end Interventions

section Diagonalization

open FixedPointSelfReferenceAndLimits

/-- A row representing the transformed diagonal supplies an observable fixed
point at its own index. -/
theorem retract_fixed_point_at_diagonal {A Y Z : Type*} (e : A → A → Y)
    (observe : Y → Z) (encode : Z → Y) (sectionLaw : Function.RightInverse encode observe)
    (f : Z → Z) (represented : ∃ a, ∀ x, e a x = encode (f (observe (e x x)))) :
    ∃ a, f (observe (e a a)) = observe (e a a) := by
  obtain ⟨a, row⟩ := represented
  exact ⟨a, (sectionLaw _).symm.trans (congrArg observe (row a).symm)⟩

/-- Both bits occur on the observed diagonal. A represented transformation
changes false and fixes the observation at its representing row. -/
theorem bool_retract_has_represented_diagonal :
    ∃ (e : Bool → Bool → Bool × Bool) (f : Bool → Bool),
      Function.Surjective (fun a => (e a a).1) ∧ f false ≠ false ∧
      (∃ a, ∀ x, e a x = (f (e x x).1, true)) ∧ ∃ a, f (e a a).1 = (e a a).1 := by
  let e (a x : Bool) := (a, a || x)
  let f (_ : Bool) := true
  have row : ∃ a, ∀ x, e a x = (f (e x x).1, true) := ⟨true, fun _ => rfl⟩
  exact ⟨e, f, fun b => ⟨b, rfl⟩, by decide, row,
    retract_fixed_point_at_diagonal e Prod.fst (fun b => (b, true)) (fun _ => rfl) f row⟩

/-- Over three residues, all rows, columns, and the diagonal may be
permutations while a specific function still differs from every row. -/
theorem latin_square_omits_a_row :
    ∃ e : Fin 3 → Fin 3 → Fin 3, (∀ a, Function.Bijective (e a)) ∧
      (∀ x, Function.Bijective (fun a => e a x)) ∧ Function.Bijective (fun a => e a a) ∧
      ∃ missing : Fin 3 → Fin 3, (∀ a, missing a ≠ e a a) ∧ missing ∉ Set.range e := by
  let e (a x : Fin 3) := a + x
  let missing (x : Fin 3) := e x x + 1
  have twice : Function.Involutive (fun x : Fin 3 => x + x) := by
    change ∀ x : Fin 3, (x + x) + (x + x) = x
    decide
  have shift : ∀ x : Fin 3, x + 1 ≠ x := by decide
  have differs (a : Fin 3) : missing a ≠ e a a := shift (e a a)
  refine ⟨e, fun a => (Equiv.addLeft a).bijective, fun x => (Equiv.addRight x).bijective,
    twice.bijective, missing, differs, ?_⟩
  rintro ⟨a, row⟩
  duper [congrFun row a, differs a]

end Diagonalization

section ModelSelection

open AlgorithmicInformationAndMDL DDF.Foundations.ProbabilityAndBayesianInference

/-- For nonnegative weights at the observed datum, the Bayes factor threshold
characterizes strict posterior order, including the equal-length case. -/
theorem posterior_lead_iff_bit_threshold {M D : Type*} [Fintype M]
    {length : M → ℕ} {likelihood : M → D → ℝ} {d : D} {a b : M} {extra : ℕ}
    (nonneg : ∀ m, 0 ≤ likelihood m d) (ha : 0 < likelihood a d) (hb : 0 < likelihood b d)
    (bits : length a = length b + extra) :
    posteriorMass (codingJoint length likelihood) b d < posteriorMass (codingJoint length likelihood) a d ↔
      (2 : ℝ) ^ extra < BayesFactor (likelihood a d) (likelihood b d) ha.le hb := by
  rw [← mdlScore_lt_iff_bayesFactor bits ha hb]
  have ab := mdl_iff_bayesian_posterior (length := length) nonneg ha hb
  have ba := mdl_iff_bayesian_posterior (length := length) nonneg hb ha
  duper [ab, ba, lt_iff_le_not_ge (α := ℝ)]

/-- With a complete code and normalized conditional laws, the joint is a
probability law and the strictly longer model leads precisely above the threshold. -/
theorem normalized_posterior_lead_iff_bit_threshold {M D : Type*} [Fintype M] [Fintype D]
    {length : M → ℕ} {likelihood : M → D → ℝ} {d : D} {a b : M} {extra : ℕ}
    (complete : ∑ m, codingPrior (length m) = 1)
    (law : ∀ m, IsProbabilityOn Finset.univ (likelihood m))
    (ha : 0 < likelihood a d) (hb : 0 < likelihood b d)
    (bits : length a = length b + extra) (positive : 0 < extra) :
    IsProbabilityOn Finset.univ (codingJoint length likelihood) ∧ length b < length a ∧
      (posteriorMass (codingJoint length likelihood) b d < posteriorMass (codingJoint length likelihood) a d ↔
        (2 : ℝ) ^ extra < BayesFactor (likelihood a d) (likelihood b d) ha.le hb) :=
  ⟨codingJoint_isProbabilityOn complete law, by omega,
    posterior_lead_iff_bit_threshold (fun m => (law m).1 d (Finset.mem_univ d)) ha hb bits⟩

end ModelSelection

/- Audit all local theorems, including generated proofs, and pin the public count. -/
run_cmd do
  let suite := `DDF.FormalTests.DuperHistoryAndInteropSuite
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (name, info) in (← Lean.getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      if name.getPrefix == suite then
        count := count + 1
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on {dep}"
  unless count == 26 do
    throwError "Expected 26 public theorems, found {count}"
  Lean.logInfo m!"Checked the foundational dependencies of all local theorems, including {count} public theorems."

end
end DDF.FormalTests.DuperHistoryAndInteropSuite
