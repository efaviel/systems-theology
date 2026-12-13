# Lean commons survey

[Review guide](README.md) · [Results](results.md) · [Extensions](extensions.md) · [Review checks](checks.md)

The external search was useful for two different jobs. It found existing treatments of results such as phase semantics, and it suggested stronger tests for DDF models, such as asking whether zero payment survives a change of equilibrium. These comparisons record leads from the earlier survey. No external checkout, search result or build is needed to read the [local proofs](results.md).

## What the index measured

The survey preserved in Git at `d22a867` reported the following SQLite index. The right column is the output of a text filter. It carries no assurance about a proof's axioms or transitive imports.

| Upstream project | Search root | Entries | Passed filter |
| :-- | :-- | --: | --: |
| `google-deepmind/formal-papers` | `PaperLib/` | 84,003 | 82,979 |
| `open-goat/pequalnp-proofs` | `lean/PEqualNP/` including `Outside/` | 142,511 | 142,511 |
| `lefttosolve2/open-math-agents` | `proofs/` | 44,394 | 42,561 |
| Combined index | | 270,908 | 268,051 |

The earlier synthesis reported missing `TauCeti` imports. A later inventory reported a separate TauCeti mirror with 33,923 Lean files. That dependency was outside the three indexed collections. Its reported presence alone cannot establish revision compatibility, transitive closure or the current availability of any repository.

The [index builder](../../../tools/build_lean_commons_index.py) samples a 4 or 8 KiB header for at most ten declaration names and a short comment summary. It scans at most a further 64 KiB for token flags. The full-text search covers this metadata, names and tags. A declaration later in a file can be invisible, and an import can introduce an assumption undetected by the filter. Stratum and topic tags overlap. Counts by tag measure retrieval coverage. Adding them double-counts entries.

The earlier reports contain neither a reproducible upstream revision manifest nor a complete log of queries. Treat the old absence claims as unresolved. Preserve upstream revisions, relevant statements, alternate spellings and search terms in any new comparison. Compare definitions, quantifiers, counterexamples, axioms and bibliographies before judging equivalence.

## Searching an existing index

The [query tool](../../../tools/query_lean_commons.py) accepts an explicit SQLite path. With a compatible index already available in the checkout, run these examples from the research directory in PowerShell. Replace the example database path with the actual one.

```powershell
$index = '.\.cache\commons.db'
python tools/query_lean_commons.py --db $index "clopper pearson" --pure-only
python tools/query_lean_commons.py --db $index --topic dp_privacy_crypto --limit 30
python tools/query_lean_commons.py --db $index --source open-math-agents --confirmed-only --pure-only
python tools/query_lean_commons.py --db $index --stratum s09_institutionsGovernance --no-outside --json
```

`--stats` reads a separately configured summary even with `--db`. The builder also has machine-specific input and output defaults. Neither offers a portable reconstruction of the old sample from this checkout alone.

## Reading the comparisons

Paths below are **search keys** from the recorded survey. Unmarked paths are relative to `PaperLib/` except for the sibling `scripts/` directory. `PEqualNP/` and `OMA/` refer to the second and third search roots above. Declaration names help locate renamed files. The final column points to a local comparison or adaptation. For exact attribution and implementation choices consult the Lean file header and imports. A methodological parallel does not imply a direct dependency.

### Logic and structure

| Question | External search keys | Local comparison |
| :-- | :-- | :-- |
| Does phase semantics characterize derivability? | `Logic/Substructural/GirardPhaseQuantale/PhaseSpaceSoundness.lean`, `Logic/LinearLogic/ProbabilisticCoherence.lean` | `girardPhase_sequent_soundComplete` treats multiplicative exponential linear logic. Compare the calculus, allowed units and direction of implication with [A14](results.md#a14-linear-resources). |
| Which assignments are obstructed? | `Combinatorics/Hall/CriticalSet.lean`, `CategoryTheory/FiberedCategory/GeneralizedLens.lean`, `CategoryTheory/KanExtension/GradedObject/ProductPushforward.lean` | Compare Hall deficiency and `GeneralizedLens` with the [signed Hall core and right Π-adjoint](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/RamanujanHalfCutExpanderRoutingAndHallLenses.lean) in `K.HIS.038`. See also `BlockTriangular`, `L_lib_3052` and `L_lib_1057`. |
| Which order data are lost? | `Combinatorics/Digraph/TransitiveReduction.lean`, `Order/Dimension/GeneralizedCrownDim.lean`, `Order/PartialOrder/HiraguchiTrotterDimension/TrotterMooreDimension.lean` | `trotterGeneralizedCrown_exactOrderDimension` and `ore_orderDim_le_two_tfae` inform the [crown embedding](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDimensionHomologyAndGroundingGL.lean) behind A1. |
| When is grounding a GL frame? | `Logic/Godel/ProvabilityModalGLTree/TreeFixedPoint.lean` | `modalGL_lobAxiom_iff_transitiveConvWF` and `deJonghSambin_explicitModalized_fixedPoint` motivate [A15](results.md#a15-rigidity-and-creation). Compare `Bisimulation` and `KripkeGoldblattThomason` for the language restriction. |
| Can a symmetric network split evenly? | `OMA/gillibert-equal-halves.lean`, `OMA/gillibert-geodesic-deletion.lean`, `Combinatorics/ExpanderRouting/ResidualEscape.lean`, `Combinatorics/ExpanderRouting/CubicExpanders.lean` | `EH.W`, `EH.W_vt` and `EH.no_split` concern the 28-vertex example. Compare [routing and half cuts](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/RamanujanHalfCutExpanderRoutingAndHallLenses.lean). Expansion alone cannot ensure isomorphic halves. |
| How can an auditor certify a boundary? | `Computability/KolmogorovComplexity/Incompleteness.lean`, `PEqualNP/MetaComplexity/L037.lean`, `PEqualNP/MetaComplexity/L009.lean` | `exists_prefix_chaitin_bound_code_uncond` and `no_prf_of_mcsp` give separate complexity comparisons for [hosted audit limits](../../../formal/ddf-lean/DDF/UnifiedReality/MindBioAndFormation/GaussianDPTradeoffAndOversightWalls.lean). Record the computability and soundness hypotheses. |
| How can a failure be witnessed? | `PEqualNP/Outside/L_pcx_676.lean`, `Meta/StyleAudit.lean`, `scripts/KernelCheck.lean` | `rationalDichotomy` and `integerFailure` suggest [integer counterexamples](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/FarkasSilhouetteEngineConleyAndPeierls.lean). `pruneDeadLetsAndElims`, `findUnusedExplicitPropHypsStrict` and `eqModProofs` concern [audit design](checks.md), a separate issue. |

### Probability and decision

| Question | External search keys | Local comparison |
| :-- | :-- | :-- |
| Which marginals determine dependence? | `Probability/Copula/Multivariate/FrechetLower.lean`, `Probability/Copula/GeneralSklar.lean` | `not_exists_least_of_three_le` and `bernoulliDiagCoupling_nonunique_sklar` illuminate the dimension threshold in [the copula analysis](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/TailRiskAumannDisagreementAndFisherPersuasion.lean). Compare A3 and A6. |
| What changes under noise? | `InformationTheory/KullbackLeibler/BlackwellUniqueInfo.lean`, `InformationTheory/VajdaPinsker/ReversePinsker.lean`, `InformationTheory/FDivergence/Contraction.lean`, `InformationTheory/FisherInformation/DataProcessing/MarkovKernel.lean` | Blackwell sufficiency, divergence contraction and Fisher information answer distinct questions about A4 and A5. Check `K.MAT.094`. |
| How much can tail reports diverge? | `Optimization/DistributionallyRobust/WassersteinTailRisk.lean` | Compare `AumannAgreement`, `WassersteinBounds` and `RubinsteinAttainment` with [A8](results.md#a8-disagreement-with-different-priors). |
| Which transfer must actually be paid? | `Optimization/GameTheory/BayesianMechanism.lean`, `Optimization/GameTheory/BayesianPersuasion.lean`, `Optimization/GameTheory/KImplementation.lean` | `isSingletonKImplementation_optimalSingletonTransfer` and `isLeast_realizedPayment_singletonKImplementation_regret` motivate [the contingent contract](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/ContingentKImplementationAndStochasticRuin.lean). Compare `QuasilinearVCG`, `SmoothnessShapleyCore` and `mo-44164` for A5. |
| What does a zero reserve cost? | `Probability/Renewal/PollaczekKhinchine/Ruin.lean` | `strictRuinProb_zero_eq_claimLoadRatio` and `strictRuinProb_expMeasure` distinguish strict from weak ruin. The local [renewal calculation](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/ContingentKImplementationAndStochasticRuin.lean) leaves a separate process-level identification step. |
| How do private signals compose? | `InformationTheory/DifferentialPrivacy/GaussianDifferentialPrivacy/Composition.lean`, `InformationTheory/DifferentialPrivacy/GaussianDifferentialPrivacy/Holder.lean`, `Probability/Decision/TradeOff/BlackwellDichotomy.lean` | `adaptiveKernelCompose_tradeoff_ge_gaussianTradeoff` supplies a comparison for [Gaussian composition](../../../formal/ddf-lean/DDF/UnifiedReality/MindBioAndFormation/GaussianDPTradeoffAndOversightWalls.lean). Compare A7, A9 and the distinct `PerfectDetectorConsensus` and `VectorClockByzantine` models. |
| What survives optional stopping? | `Statistics/Confidence/AnytimeValid/VilleEProcesses.lean`, `Statistics/Sequential/Ville.lean` | `IsEProcess`, `likelihoodRatio_gro_ae_unique` and `eBH_fdr_control_stopped_eProcesses` distinguish growth optimality from false discovery control in [A10](results.md#a10-audits-and-repeated-attempts). |
| What generalizes under shift? | `Probability/EmpiricalProcess/VCSampleComplexity.lean`, `Probability/PacBayes/Basic.lean`, `Statistics/DecisionTheory/ConformalEValueKnockoff/WeightedConformalGap.lean`, `Statistics/ClopperPearson/Basic.lean` | Compare [learning and calibration](../../../formal/ddf-lean/DDF/UnifiedReality/MindBioAndFormation/ShiftedPacBayesGoodhartAndClinicalShift.lean), [sample uncertainty](results.md#a12-conditional-estimates-from-observed-counts) and `NeymanInversionVille`. For A13 and A18 compare `Agreement`, `LeCamMixture` and `BayesAdmissibilityMinimax`. |
| Which tail bound transfers? | `OMA/mo-447765.lean` | `mo-447765` concerns reference-prior KL disintegration. Compare `mo-460574`, `oeis-a226187` and `mo-171692` for Rényi caps, harmonic deadlines and failure of binary KL orderings on three states. See [A17](results.md#a17-finite-evidence-and-finality). |

### Physics and dynamics

| Question | External search keys | Local comparison |
| :-- | :-- | :-- |
| What does a Cauchy clock settle? | `Geometry/Lorentzian/BernalSanchezSplitting.lean`, `Geometry/Lorentzian/CauchyHorizonGenerator.lean` | [Curved splitting](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/CurvedSpacetimeBernalSanchezProvidence.lean) examines causal access, nonconstant lapse and punctured horizons (`K.PHY.048`). |
| Which restrictions are quantum? | `LinearAlgebra/QuantumInformation/KochenSpecker.lean`, `LinearAlgebra/QuantumInformation/PetzRecovery.lean` | `conwayKochen_uncolorable` and `exists_isNonContextualValueMap_fin_two` bear on [contextuality](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/ConwayKochenMonogamyAndNonSemialgebraicDPI.lean). `petzRecovery_eq_kmsSandwich` concerns channel recovery in `K.MAT.094`. |
| Can finitely many polynomial tests decide membership? | `OMA/itp-entropy-region.lean` | Compare `OMA.disproof` and `N27.verified` with `four_party_entropy_wall` for the closure of the four-variable entropy region (`K.PHY.047`). |
| How do local rates constrain global dynamics? | `Analysis/ODE/DetailedBalance.lean`, `Probability/StatisticalMechanics/GibbsIsingPhase.lean`, `Dynamics/Attractor/GlobalAttractorLyapunovConley/GlobalAttractorConley.lean`, `Dynamics/Topological/ChainPoset/CompleteLyapunov.lean` | [Detailed balance](results.md#a3-correlated-errors), Peierls reset heat and [Conley trapping](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/FarkasSilhouetteEngineConleyAndPeierls.lean) use different hypotheses. Compare `IsTrappingRegion` and `CompleteLyapunov`. |
| How far does a trajectory result extend? | `OMA/CollatzConjecture.collatz_conjecture.R4.H1.lean` | The recorded Tao comparison concerns logarithmic density. [Steiner's theorem](../../../formal/ddf-lean/DDF/FrontierDiscovery/CollatzSyracuseContractionAndParityVectors.lean) concerns a restricted cycle. Neither is an unrestricted termination result. |

## Before reuse

* Treat `--pure-only` as triage. Recheck proof terms and the entire import graph with the target toolchain. The survey flagged `Dynamics/Attractor/LogisticCascade.lean` for `megatheorem` declarations and `Dynamics/Lyapunov/ConverseLyapunov.lean` for an indirect dependency through `Lyapunov/Defs`. Confirm both on the chosen revision.
* For OMA distinguish submitted proofs from statement stubs and review flags. The earlier review found comment-only matches in `gillibert-geodesic-deletion`. A raw token search can err in either direction.
* Keep upstream attribution and license notices with adaptations. Verify the license of each file at the selected revision.
* Treat standard ingredients as background. These include Sauer-Shelah, Gibbs and Bellman identities, one-dimensional auction and transport rules, finite matching, basic modal and Barcan results, Kraft coding, Rice and Gödel results, and elementary graph bounds. A stronger applied claim needs its own hypotheses and witness.
