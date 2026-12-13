# Results and counterexamples

[Review guide](README.md) · [Extensions and open questions](extensions.md) · [External comparisons](commons.md) · [Review checks](checks.md)

The original register used A1 through A19 for candidate results and added P and B labels for related work. The entries below retain those handles. Each points to a formal statement or example. A counterexample establishes a failure of implication in the specified model. A sharp bound also needs an example attaining it or excluding an improvement. The [compiled catalog](../../../kernel/conclusions.md) gives the exact scope of each `K.*` export.

## Observation and physical models

### A1 Reconstruction

How many events can hide an ambiguity? [Two ten-event wirings](../../../formal/ddf-lean/DDF/FrontierDiscovery/SpacetimeCausalSetReconstructionAndDiscreteness.lean) share chain and interval data while differing in their square structure. The later [minimum-size proof](../../../formal/ddf-lean/DDF/FrontierDiscovery/CausalSetGlobalMinimalityAndFourEventInvariants.lean) answers the question across bounded causal sets, beyond regular wirings.

* `exact_global_minimum_chains_intervals_is_seven` allows reversal of the order when testing equivalence. Antichains distinguish its seven-event examples.
* `exact_global_minimum_five_invariants_is_eight` adds antichains, degree profile and induced three-event counts. The minimum is eight under either direct isomorphism or isomorphism up to duality. The witnesses have zero and one four-event squares respectively.

`K.PHY.045` records the minima. [Order dimension](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDimensionHomologyAndGroundingGL.lean) separates the ten-event interiors by embedding a crown in one of them (`K.PHY.046`). [Higher decks](extensions.md#extremal-problems) ask how this cost changes with the size of the observation.

### A2 Clocks and causal access

In the [linear model](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/RelativisticProvidenceAndEternity.lean), `linear_course_iff_open_path` compares a complete course with a sequential path. Check the finite observation condition against `tailPlan`. In [three spatial dimensions](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/ThreePlusOneRelativityAndHorizons.lean), `earlier_in_every_3d_frame_iff_causal` restricts invariant order to the causal relation. Three observers can order spacelike events differently. `horizon_excludes_individual_response` limits later signals, while `equal_time_transverse_slice_ball` leaves an open ball of initial data outside the petitioner's past.

Compare `K.PHY.043`, `K.PHY.044` and the [curved splitting model](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/CurvedSpacetimeBernalSanchezProvidence.lean) (`K.PHY.048`). A choice of global Cauchy clock alone gives no signal path across a horizon.

### A3 Correlated errors

For length $L\ge2$, fitness advantage $\sigma>1$, common marginal $0<p<1$ and the specified detailed balance inequality, [the coupling theorem](../../../formal/ddf-lean/DDF/UnifiedReality/CrossLayerSpine/StrandedIslandsMultiHop.lean) orders three necessary dissipation floors. In order they correspond to existence of a joint error law, [independent sites](../../../formal/ddf-lean/DDF/FrontierDiscovery/ThermalDetailedBalanceEigenDissipationFloor.lean) and retention under every joint law.

$$
-\log(\sigma-1)
<-\log(\sigma^{1/L}-1)
<-\log\left(\frac{\sigma-1}{L\sigma-(\sigma-1)}\right).
$$

Read `coupled_eigen_dissipation_hierarchy_and_proofreading_lift` alongside `K.PHY.033`. The strict ordering can hold even when a negative floor supplies no positive lower bound.

### A4 Effective information

An apparent gain under coarse observation can come from changing how interventions are weighted. The [original gain formula](../../../formal/ddf-lean/DDF/FrontierDiscovery/EmergentDownwardCausationInformationMeasure.lean) treats conserved labels. For [finite strongly lumpable chains](../../../formal/ddf-lean/DDF/FrontierDiscovery/GeneralGoodhartMonotonicityAndLumpableEmergence.lean), `lumpable_matched_interventions_nonpositive_gain` and `lumpable_strict_ei_gain_implies_reweighting` separate matched interventions from reweighting. Balanced lumpings cannot give positive gain (`K.MND.051`). A [noisy channel comparison](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/TailRiskAumannDisagreementAndFisherPersuasion.lean) uses Blackwell sufficiency. It does not remove the lumpability hypothesis from the first theorem.

## Disclosure and collective action

### A5 Pricing information

[Full disclosure](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/DynamicalPhasesDisclosureAndSolvency.lean) at $\mu=(T-R)/(T-P)$ gives the spread from $R$ onto $\{P,T\}$ and the specified Tit-for-Tat threshold. [Routing and auction costs](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/ZeroKnowledgePersuasionAndGovernance.lean) share a variance term with the [binary Price model](../../../formal/ddf-lean/DDF/UnifiedReality/MindBioAndFormation/BioPlanetaryAndClinicalMirage.lean) (`K.MAT.091`, `K.BIO.024`).

The test for generalization is `nonquadratic_myerson_breaks_variance_pricing`. With allocation $x(v)=v^2$, laws with mean $1/2$ and variance $1/8$ give payment premiums $5/48$ and $7/48$. The half-variance rule depends on the payoff form. For the six-versus-five capture example, [contingent implementation](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/ContingentKImplementationAndStochasticRuin.lean) restores six at zero realized payment in the selected equilibrium. A second equilibrium still raises collateral requirements (`K.BIO.025`).

### A6 Source inspection

[Partial transparency](../../../formal/ddf-lean/DDF/FrontierDiscovery/OpenSourceGameTheoryPartialTransparency.lean) gives an attained two-branch threshold for strict cooperation under every coupling of fixed inspection marginals. In `independence_reversal`, the payoffs are $(10,3,1,0)$, recognition $2/3$ and false acceptance $1/4$. Independent inspections sustain the conditional program. Shared inspections or perfect independent recognition make defection dominant in that menu. Read `dominance_menu_counterexample` and `strict_all_tables_iff` before enlarging the program class (`K.MND.008`).

### A7 Private deterrence

For a [one-period repair game](../../../formal/ddf-lean/DDF/FrontierDiscovery/DifferentiallyPrivateForgivingDeterrenceFrontier.lean), let $d$ be the discount factor, $s=e^\varepsilon$ the privacy ratio, $a$ the false-alarm cap and $r=\min(a,1/(s+1))$. In `sustainableGains_eq` the attainable gains form the closed interval

$$
\left[0,\frac{d(R-P)(s-1)r}{1+dr}\right].
$$

The same capped response attains all gains in the interval. [Finite signals and repeated punishment](../../../formal/ddf-lean/DDF/FrontierDiscovery/GeneralDPDeterrenceAndPartialVestingEscrow.lean) give `t_round_approx_dp_deterrence_frontier` (`K.INS.058`). [Gaussian tradeoffs](../../../formal/ddf-lean/DDF/UnifiedReality/MindBioAndFormation/GaussianDPTradeoffAndOversightWalls.lean) compare mechanisms at low false-alarm rates and distinguish a fixed sensor from a designed one (`K.INS.059`).

### A8 Disagreement with different priors

For the normalized Lipschitz observable in [the common component bound](../../../formal/ddf-lean/DDF/FrontierDiscovery/AumannWassersteinDisagreementBound.lean), the report gap is bounded by $e_1+W_1(\mu_C,\nu_C)+e_2$, with priors conditioned on the common component $C$. [Informative partitions](../../../formal/ddf-lean/DDF/Foundations/UnifiedProbabilityAndCslibPhaseSoundness.lean) on six states attain a gap of $1/2=W_1$, so coefficient one is necessary even with distinct, nontrivial partitions (`K.MAT.093`). [Tail risk](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/TailRiskAumannDisagreementAndFisherPersuasion.lean) localizes the Lipschitz assumption to the observed cell and gives sharp $1/\varepsilon$ amplification for conditional value at risk (`K.MAT.094`).

### A9 Delayed consensus and escrow

[Collective vesting](../../../formal/ddf-lean/DDF/FrontierDiscovery/UnifiedFrontierNoveltyDiscoverySynthesis.lean) exposes the incentive shortfall when an asynchronous verdict can fail to arrive. For $n\ge2$ under agreement and validity, `consensus_escrow_shortfall` gives an exact test. Every admissible run eventually guarantees the optimal margin less $\delta$ exactly when $\delta$ is at least $q$ times the balanced award. In [partial vesting](../../../formal/ddf-lean/DDF/FrontierDiscovery/GeneralDPDeterrenceAndPartialVestingEscrow.lean), `robust_escrow_margin_iff` and `optimal_private_vesting_iff` allow arbitrary couplings of private reviews. Changing the vesting rule changes who bears the cost of delay (`K.INS.058`).

## Ranking and selection

### A10 Audits and repeated attempts

[Public compliance](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/ZeroKnowledgePersuasionAndGovernance.lean) distinguishes two valid witnesses from full public disclosure. [Anytime testing](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/AntiCaptureVerificationAndOpacity.lean) and [the restart calculation](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/PhilologyLatticeAndTranslation.lean) answer different questions. At per-round soundness error $1/2$ and privacy ratio 15, four rounds give $1/16$ in one attempt. Two independent attempts yield $31/256$, above that threshold. Five rounds permit two attempts under the threshold, but three exceed it. Count attempts explicitly when reading `four_rounds_broken_by_two_restarts`. In the separate `calibrated_marker_first_crossing` test, a first hit at 230 requires all 230 markers to be ordinary. For simultaneous stopped tests, see `K.INS.059`.

### A11 Convergence and retention

[Retraining dynamics](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/DynamicalPhasesDisclosureAndSolvency.lean) exhibit a $7/8$ contraction into an absorbing trap. `strict_contraction_retention_budget` requires $K<1$. The specific critical recurrence at $K=1$ decays at order $1/n$. Under $\gamma u<1$ the model's logistic parameter stays below 2, outside the period-two window. [Conley trapping](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/FarkasSilhouetteEngineConleyAndPeierls.lean) asks which obstructions persist under changes of coordinates (`K.ONT.032`). Compare the [later formation models](extensions.md#formation-and-action) for limits on recovery.

### A12 Conditional estimates from observed counts

[The empirical tables](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/EmpiricalRealDataCrossLayer.lean) give an obstruction at the observed Bodien proportions $36/79$ and $43/112$. Their one-sided bounds overlap at $\alpha=1/40$, so that arithmetic alone cannot establish a population obstruction. The Claassen calculation similarly separates a point threshold $L>7$ from the finite-sample cutoff 14.

[The binomial model](../../../formal/ddf-lean/DDF/FrontierDiscovery/UncertaintyRobustClinicalAndLearningBounds.lean) separates the fixed-trigger intersection-union test from the de-attenuation assumptions. Under `bodien_iut_sharpened_floors`, with $s_{\rm CMD}\le s_N$ and the specified $39/40$ coverage construction, the modeled prevalence and double-negative posterior exceed 0.407207 and 0.262981 at zero false positives. Allowing a false-positive rate through 5% lowers those floors to 0.3383 and 0.2185. For other sensitivity ratios check the positive denominator hypothesis (`K.PER.044`).

### A13 Sensitivity of a decision

[Observed losses and regrets](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/EmpiricalRealDataCrossLayer.lean) and [their perturbations](../../../formal/ddf-lean/DDF/FrontierDiscovery/UncertaintyRobustClinicalAndLearningBounds.lean) answer separate questions (`K.PER.044`).

* UCI Heart gives a stratified cost of 563 against 617 for the best pooled rule under the specified loss. Every feasible relabeling of fewer than six cases preserves strict dominance. `sixHungarianFlips` witnesses the boundary.
* Roediger and Karpicke's experiment 2 gives a unique minimax choice of SSST with regret $1/20$ at the recorded values. `roediger_no_positive_radius` and `roediger_local_slice` distinguish an open neighborhood from a lower-dimensional region of stability.
* The separate finite-bin bound $\mathrm{TV}\le2\,\mathrm{AUC}-1$ depends on concavity of the ROC. Check that shape assumption before using the risk calculation in `farquhar_sharma_concave_roc_hallucination_floor`.

## Logic, identity and interpretation

### A14 Linear resources

**General priority claim withdrawn.** The [survey](commons.md#logic-and-structure) identified existing formalizations of phase semantics and Hall deficiency. The [Cslib construction](../../../formal/ddf-lean/DDF/Foundations/UnifiedProbabilityAndCslibPhaseSoundness.lean) proves `phaseSpace_sound` for its calculus and exhibits a two-point countermodel in `charge_balance_necessary_not_sufficient` (`K.MAT.093`).

The narrower [ledger question](../../../formal/ddf-lean/DDF/FrontierDiscovery/SubstructuralDeonticLinearLogicOfMoralDebt.lean) has a constructive answer in `ledger_iff_integerValid`. Compare `one_payment_cannot_clear_two` with `exponential_collapse` to see what changes when copying is allowed. [Reconstruction by `Pi.comap`](../../../formal/ddf-lean/DDF/FrontierDiscovery/CategoryTheoreticUniversalPropertiesOfUnifiedReality.lean) and [bidirectional lenses](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/RamanujanHalfCutExpanderRoutingAndHallLenses.lean) address a separate question about transport (`K.HIS.038`).

### A15 Rigidity and creation

[The classification](../../../formal/ddf-lean/DDF/FrontierDiscovery/QuantifiedModalOntologyAndHigherOrderCollapse.lean) uses **four Boolean fields**, giving sixteen configurations. Five are consistent. Among these, one forces collapse and two permit a Godlike individual with contingent creation. `ordered_mixed_budget_iff` gives the two minimal ordered budgets (worlds, individuals) of $(2,3)$ and $(3,2)$. Compare `reversible_two_by_two` when the order condition changes.

In [the simplicity model](../../../formal/ddf-lean/DDF/Rivals/ClassicalThomisticSimplicity.lean), rigid will yields `modalCollapse_iff_intrinsicContent_of_rigid_will` while `realizes_any_creation_profile` supplies singleton-act witnesses. [The taxonomy](../../../formal/ddf-lean/DDF/Meta/ModalCollapseMasterTaxonomy.lean) and [grounding frames](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDimensionHomologyAndGroundingGL.lean) distinguish the language levels `L0..L3` from `L4` and the modal definability limit for `OrderedAccess`. Aseity here requires presence as well as $\Box\bot$ (`K.PHY.046`).

### A16 One bearer and two respects

[Incidence frames](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/TheologyIncidenceAtonementCosmic.lean) classify what holds of a bearer, of a nature, of both or of neither. [The countdown test](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/RelativityEternityIncarnationAndRivals.lean) needs both respects. Compare `one_bearer_two_readouts` with `countdown_needs_both_respects`. [Corporate repair duties](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/RedressDeismIncidenceAndWillAnchor.lean) distinguish originating culpability from responsibility attached to an office. [Two-level care](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/FourFinalRivalsAndUniversalInvariance.lean) realizes all four classes (`K.ONT.031`). The shared classification leaves the meaning of each predicate to its model.

### A17 Finite evidence and finality

For [measurable open-life events](../../../formal/ddf-lean/DDF/Hinges/FreeRefusalVsRestorativeGraceHinge.lean) with positive stay chance at every step, the probability of remaining unsettled forever is positive exactly when the settlement hazards are summable (`K.HNG.043`). `same_prefix_opposite_tail_twins` constructs a harmonic and a summable continuation of the same finite record (`K.HNG.044`).

Compare the [voluntary-seal assumptions](../../../formal/ddf-lean/DDF/Reality/JusticeRedressAndFinality.lean), [heterogeneous populations](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/GeneralizedHingeIdentificationAndFinality.lean) and [Rényi reserve caps](../../../formal/ddf-lean/DDF/UnifiedReality/MindBioAndFormation/ShiftedPacBayesGoodhartAndClinicalShift.lean). The later `K.HNG.049` through `K.HNG.052` separate eventual outcomes, rates, almost-sure settlement and pathwise deadlines. `K.PER.053` further distinguishes a probability deadline from voluntary assent.

### A18 Survival and belief

[Reflected histories](../../../formal/ddf-lean/DDF/Extensions/EvolutionaryReliabilityAndEAAN.lean) preserve survival predictions at every horizon while complementing posterior reliability. `Ecology.survival_only_minimax_error` gives half the posterior gap. In `indistinguishable_survival_opposite_policies`, posteriors $33/38$ and $5/38$ induce opposite unique optima. This is a limit on inference from survival alone. Compare the [later missing-outcome interval](extensions.md#formation-and-action).

### A19 Text and translation

[The forward compiler](../../../formal/ddf-lean/DDF/Kernel/ForwardPremiseCompiler.lean) and [the selected corpus](../../../formal/ddf-lean/DDF/Kernel/ExpandedTextualCorpusSynthesis.lean) supply the original 53-passage example. The [witness criterion](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/PhilologyLatticeAndTranslation.lean) `forced_survives_iff_witness_survives` quantifies over selections, extending the pairwise question to all $2^{53}$ subcorpora by proof. This does not require enumerating them or treating this selection as the entire source registry.

[Stemma repair](../../../formal/ddf-lean/DDF/History/CanonFormationAndTextualTransmission.lean) removes crossing patterns. `uncontaminated_witness_survives_every_minimal_repair` links the repair test to inference. `faithful_translation_iff_kernel_refines_contexts` asks when a lexical merge preserves distinctions (`K.HIS.037`). [Laminar incidence](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/RamanujanHalfCutExpanderRoutingAndHallLenses.lean) gives total unimodularity, while three crossing pairs can give determinant $-2$ (`K.HIS.038`). For the newer language pipeline, see [the checks](checks.md#textual-evidence).

## Related constructions

The P entries connect a result to a second model. The B entries supply controls, alternative explanations or established mathematics used in the argument.

| ID | Construction and scope |
| :-- | :-- |
| P1 | [Multicalibration and threshold audits](../../../formal/ddf-lean/DDF/FrontierDiscovery/UniversalCalibrationAndOmnipredictionBounds.lean) constrain omniprediction. Compare the dependence on level count for per-cell error with the shifted $L^1$ bound in `K.MND.052`. |
| P2 | [Three policies](../../../formal/ddf-lean/DDF/FrontierDiscovery/GoodhartPhaseTransitionsAndDistributionalShift.lean) exhibit thresholds $\log a$ and $2\log a$. [The general theorem](../../../formal/ddf-lean/DDF/FrontierDiscovery/GeneralGoodhartMonotonicityAndLumpableEmergence.lean) characterizes monotonicity for all priors by proxy order consistency and gives minimality for an interior reversal (`K.MND.051`). |
| P3 | [Binary experiments](../../../formal/ddf-lean/DDF/UnifiedReality/CrossLayerSpine/CrossGeneratorCouplings.lean) obey $E\lvert q-\mu\rvert=2\mu(1-\mu)\,\mathrm{TV}$. In `contractive_recalibration_iff` strict contraction rules out informative recalibration under the specified law (`K.MAT.092`). |
| P4 | [Respite](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/RespiteLamentAndHorrorCorridor.lean) gives a minimum duration, an unconditionality test and `punished_lament_voids_endorsed_defeat` (`K.SUF.016`). |
| P5 | [Monogamy](../../../formal/ddf-lean/DDF/FrontierDiscovery/MultipartiteEntanglementMonogamyAndHolism.lean) uses fixed settings. Compare the [magic-square and GHZ](../../../formal/ddf-lean/DDF/FrontierDiscovery/QuantumContextualityKochenSpeckerAndRealism.lean) parity optima $5/6$ and $3/4$ with the separate 37-test construction in `K.PHY.047`. |
| P6 | [Recycled matter](../../../formal/ddf-lean/DDF/FrontierDiscovery/RecycledMatterHallObstructionAndGapTrilemma.lean) obstructs strict matter-coupled identity (`K.ONT.019`). Compare A14 for a distinct resource constraint. |
| P7 | [Flat FRW incompleteness](../../../formal/ddf-lean/DDF/DeepReality/BGVGeodesicIncompleteness.lean) concerns geodesics. [Observed currents and reset heat](../../../formal/ddf-lean/DDF/FrontierDiscovery/ObservedCurrentTURAndRedundantResetHeat.lean) concern coarse observation and redundant storage. See the Peierls model in `K.ONT.032` for a volume-dependent bound. |
| P8 | [Cross-layer transfers](../../../formal/ddf-lean/DDF/UnifiedReality/CrossLayerSpine/OneRealityIntersection.lean), [profile realizability](../../../formal/ddf-lean/DDF/Meta/SafeguardingFormalVerificationSuite.lean) and [rank-compatible graph repair](../../../formal/ddf-lean/DDF/FormalTests/ClaimGraphRevisedGovernanceModel.lean) check different properties. A dependency can be genuine while the specification omits an outcome. |
| B1 | [Self-approving standards](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/RedressDeismIncidenceAndWillAnchor.lean) satisfy an external anchor exactly when it excludes nothing in the stated model. Compare the grammar leakage test in A19. |
| B2 | [Surety and pardon](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/AtonementSuretyAndChristologyHinge.lean) separate mandatory collection from free pardon. The latter allows a commissioned envoy. Check consent independently. |
| B3 | [Bearer-preserving transport](../../../formal/ddf-lean/DDF/FrontierDiscovery/BearerPreservingOptimalTransportRedress.lean) distinguishes a delay of two from zero even when the aggregate Wasserstein distance is zero. |
| B4 | [Rival models](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/FourFinalRivalsAndUniversalInvariance.lean) give zero KL information for truth-insensitive channels across belief types. Separate examples test somatic constraint and the $\beta<1$ boundary for axiarchism. |
| B5 | [AND and OR dependencies](../../../formal/ddf-lean/DDF/Rivals/NaturalisticMoralRealism.lean) can have identical edges and opposite irreducibility verdicts. `silentRefusal` in P8 shows why realizing all $2^{12}$ profiles cannot establish completeness of the specification. |
| B6 | [Common shocks](../../../formal/ddf-lean/DDF/Foundations/FrechetCouplingAndCommonShock.lean) put a floor $q$ under unanchored review. [A decoupled reviewer](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/AnchoredTransmissionGatedCommittee.lean) can break it. Compare [premise voting](../../../formal/ddf-lean/DDF/Kernel/LogicEngine.lean) with a unanimity ratio peaking at $34/11$ for three readings. |
| B7 | [Cascade learning](../../../formal/ddf-lean/DDF/FrontierDiscovery/AuditedCascadeInfiniteScheduleZeroOneLaw.lean) requires infinitely many audits, even at zero density. [Middle knowledge](../../../formal/ddf-lean/DDF/Rivals/MolinismAndMiddleKnowledge.lean) permits $\lvert B\rvert^{\lvert C\rvert}$ completions. [Prefix codes](../../../formal/ddf-lean/DDF/Reality/ReductArenaAndClauseGrammar.lean) compare the 256 three-variable Boolean functions in two grammars, with a 16-bit upper bound. |
| B8 | [Steiner's one-circuit result](../../../formal/ddf-lean/DDF/FrontierDiscovery/CollatzSyracuseContractionAndParityVectors.lean), [FLP](../../../formal/ddf-lean/DDF/FrontierDiscovery/DistributedConsensusFLPImpossibility.lean), [cloning](../../../formal/ddf-lean/DDF/FrontierDiscovery/GisinMassarCloningVsPointerBroadcasting.lean) and [backdoor adjustment](../../../formal/ddf-lean/DDF/Interop/CausalDoCalculusAndIdentifiability.lean) are formalizations of existing results. The one-circuit theorem leaves the full Collatz conjecture open. |
