# DDF Lean architecture

[Verification](README.md) · [Research by subject](../../docs/research/library/README.md) · [Find a declaration](../../tools/research/README.md) · [Working papers](../../papers/README.md)

Choose the smallest layer that contains your question. A source record can inform a reading. A reading can determine a model premise. A proof can require a mathematical lemma. These relationships have different meanings. The [graph](../../tools/research/README.md#use-the-data-independently) stores them separately.

## Four routes through the project

1. **Sources to readings.** [Sources](DDF/Sources.lean) defines typed evidence. [Philology](DDF/Kernel/PhilologySchema.lean) assesses a reading before downstream theological or policy choices. The audit checks the isolation of these modules. [TextLogic](TEXTLOGIC.md) records its own passage windows and claim overlays.
2. **Readings to results.** [The premise compiler](DDF/Kernel/ForwardPremiseCompiler.lean) assigns a formula with explicit scope. [The extended corpus](DDF/Kernel/ExpandedTextualCorpusSynthesis.lean) varies the available evidence. [A joint perturbation](DDF/Kernel/JointScopeSensitivity.lean) varies both. A profile experiment in [LogicEngine](DDF/Kernel/LogicEngine.lean) has a separate set of inputs.
3. **Mechanisms to combinations.** [Foundations](DDF/Foundations/) and [groundings](DDF/Groundings/) supply mathematics and library interfaces. [FrontierDiscovery](DDF/FrontierDiscovery/) contains reusable domain results, such as the Gibbs reweighting criterion. [UnifiedReality](DDF/UnifiedReality.lean) combines them with further constraints, such as when a score can actually be recovered from a record. [Rivals](DDF/Rivals/) supply alternative models for comparison.
4. **Proofs to public claims.** [Registry checks](DDF/Kernel/RegistryVerification.lean) enforce a specific contract for published results. [The compiler](CompileMain.lean) renders the [reports](../../kernel/README.md). A verified theorem can support an experiment before it enters this registry.

## Fifteen starting points

| Module | What to check |
| :-- | :-- |
| [Schema](DDF/Sources/Schema.lean) | Read the source types for Scripture, bounded empirical anchors, dated testimony, formal premises and the separate archive. |
| [PhilologyLattice](DDF/Kernel/PhilologyLattice.lean) | Inspect which readings the original-language constraints exclude or leave open. |
| [LogicEngine](DDF/Kernel/LogicEngine.lean) | Trace compileProfileFromReadings into evaluateProfile. Check rejection of an inadmissible reading before comparing profiles. |
| [MultiStudyMetaCalibration](DDF/Kernel/MultiStudyMetaCalibration.lean) | Compare pooling and shared-voice assumptions in Hinge 3. Keep the dependence parameter visible when citing a bound. |
| [RegistryVerification](DDF/Kernel/RegistryVerification.lean) | Locate the checks on registered theorem declarations, proof dependencies and the topological certificate. |
| [ModalAndOntology](DDF/Foundations/ModalAndOntology.lean) | Inspect modal accessibility, identity and invariance under bisimulation. |
| [NonFungibleMatchingAndPhase](DDF/Foundations/NonFungibleMatchingAndPhase.lean) | Follow the matching assumptions that preserve individual standing when resources have limited uses. |
| [CanonicalPurposeTower](DDF/Reality/CanonicalPurposeTower.lean) | Read the hierarchy of physical, biological, cognitive and institutional constraints and locate the added normative postulates. |
| [InverseDivinitySolver](DDF/Reality/InverseDivinitySolver.lean) | Find the inverse question. Which policies and source models are still feasible after observing aggregate constraints? |
| [SingleCarrierAttributeLadderAndHingeExtensions](DDF/UnifiedReality/MetaphysicsAndTheology/SingleCarrierAttributeLadderAndHingeExtensions.lean) | Compare the finite attribute ladder with GeneralCosmos over arbitrary carriers. Inspect swapScope2 and contingentRootScope2. |
| [FourPillarsAndSharedBudgetCoupling](DDF/UnifiedReality/MetaphysicsAndTheology/FourPillarsAndSharedBudgetCoupling.lean) | Trace grounding, the modal collapse classifier, the bisimulation limit and the voluntary-seal trilemma into the shared household budget. |
| [TheodicyArenaAndSixEngineIndependence](DDF/UnifiedReality/JusticeAndInstitutions/TheodicyArenaAndSixEngineIndependence.lean) | Separate the operational independence tests from the assumptions of the theodicy models. Compare the animal-pain control. |
| [UnifiedCrossHingeMinimaxJusticeAndHumility](DDF/UnifiedReality/JusticeAndInstitutions/UnifiedCrossHingeMinimaxJusticeAndHumility.lean) | Check which actions satisfy all five-hinge scenarios and where minimax pricing enters. |
| [OneRealityIntersection](DDF/UnifiedReality/CrossLayerSpine/OneRealityIntersection.lean) | Inspect the cross-scale constraint atlas, rival-invariant laws and coordinates still left open. |
| [Audit](DDF/Audit.lean) | Compare expectedOwnedModules and expectedLayerCounts to the imported environment, then repeat at runtime. |

## Eight collections inside UnifiedReality

| Library | Example question |
| :-- | :-- |
| [Combinatorics and graphs](DDF/UnifiedReality/CombinatoricsAndGraphs/) | [Which local moves reach a global optimum?](../../docs/research/math/README.md) |
| [Cross-layer results](DDF/UnifiedReality/CrossLayerSpine/) | What does a constraint on one scale forbid, price or leave open on another? |
| [Domain synthesis](DDF/UnifiedReality/DomainSynthesisBridges/) | Which independent results supply the hypotheses of a combined theorem? |
| [Hinges and calibration](DDF/UnifiedReality/HingesAndCalibration/) | [Which contrasts survive a shared baseline and correlated failure?](../../docs/research/methods/contrasts.md) |
| [Justice and institutions](DDF/UnifiedReality/JusticeAndInstitutions/) | [How much of an ordered proxy survives uncertainty?](DDF/UnifiedReality/JusticeAndInstitutions/ObservableProxy.lean) |
| [Metaphysics and theology](DDF/UnifiedReality/MetaphysicsAndTheology/) | [Which assumptions select a given attribute or identity criterion?](../../docs/research/theology/README.md) |
| [Mind, biology and formation](DDF/UnifiedReality/MindBioAndFormation/) | [How many intervention trials separate three mechanisms?](DDF/UnifiedReality/MindBioAndFormation/InterventionCodes.lean) |
| [Quantum theory and relativity](DDF/UnifiedReality/QuantumAndRelativity/) | [Can several observers share one physical instrument?](../../docs/research/physics/joint-records.md) |

## Inventory, independence and verification

[Audit.lean](DDF/Audit.lean) is authoritative for the layer counts and the names checked at each stage. [Main.lean](Main.lean) reports the runtime inventory. Each gate uses [Tarjan's algorithm](DDF/Meta/TarjanAxiomAudit.lean) to compute transitive axiom dependencies and cross-checks them with Lean. [The hygiene and vacuity checks](DDF/Meta/KernelHygieneAndVacuityAudit.lean) inspect the actual expressions, including dead terms and assumptions in the premise telescope. See [how to run the gates](README.md#verify-the-library).

The [research index](../../tools/research/README.md) adds two ways to audit a connection. The conclusion graph follows the registered dependencies. The compiled declaration graph traces intermediate constants, including definitions and generated proofs. A theorem's namespace can differ from the file that defines it. Verify the module and source range in Lean before moving a result.

The [three-problem archive](../ddf-explorations/ThreeProblems/README.md) distinguishes promoted files, compatibility imports, experiments and open obligations. A successful production audit covers the names in its own inventory. Replay a separate target before citing an exploratory endpoint.
