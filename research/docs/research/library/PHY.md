# Physics and Cosmology

[All areas](README.md) · [Collection](../physics/README.md)

## Can a local gain in order coexist with dissipation?

[K.PHY.033](../../../formal/ddf-lean/DDF/FrontierDiscovery/ThermalDetailedBalanceEigenDissipationFloor.lean#L458) uses [K.BIO.001](../../../formal/ddf-lean/DDF/Physics/InformationThermodynamicsAndLife.lean#L74) from [Biology and Origins](BIO.md) in its verified proof dependencies.

Entropy export can offset a fall in internal entropy

**Investigation**

Track the boundary and the exported entropy term explicitly. Then contrast that accounting with the separate resource constraints on shared quantum records.

## Related studies

These connections are editorial. The proof relationship above comes from the kernel export.

- [study:joint](../../../formal/ddf-lean/DDF/Reality/GroundingObservations.lean#L251) · What disappears when observations are separated?
- [study:cells](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/SignedRecordCells.lean#L162) · An exact common device test with noisy binary records
- [study:triple](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/ThreeReaderCriterion.lean#L233) · Four intervals decide whether three noisy readers can share a device
- [study:panels](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelEnvelope.lean#L162) · Four readers can agree where five are impossible
- [study:seven-rows](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/SevenRows.lean#L142) · When can two qubit detectors agree on every pair?
- [study:detector-interval](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelInterval.lean#L354) · Which detectors agree with the same calibration?
- [study:detector-stability](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelStability.lean#L360) · How much can a small panel error grow?
- [study:detector-instability](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelInstability.lean#L200) · When can exact identification fail under tiny errors?
- [study:detector-check](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCertificate.lean#L132) · Can one unexpected-output counter check a detector?
- [study:sharp-counter](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCounter.lean#L184) · How much can the pairs and one counter miss?
- [study:optimal-probe](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelProbe.lean#L425) · Which state should drive a missing-word counter?
- [study:panel-rate](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelRate.lean#L155) · How does conditioning affect reconstruction from pairs?
- [study:panel-balanced](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelBalanced.lean#L251) · Can a well-characterized detector still hide a large parity change?
- [study:panel-frame-test](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelObservable.lean#L150) · Can pairs certify the conditioning needed for reconstruction?
- [study:panel-projection](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelProjection.lean#L142) · How much of the smallest singular value survives projection?
- [study:panel-memory](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelMemory.lean#L176) · Can adaptive probes reduce the number of calibration shots?
- [study:panel-inversion](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelInversion.lean#L81) · What if the readout loses exactly one linear combination?
- [study:panel-ic-boundary](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelBoundary.lean#L100) · When can indistinguishable detectors disagree on state identification?
- [study:panel-four-bit](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelFourBit.lean#L147) · Can pairs determine all sixteen outcomes of a three-level detector?
- [study:panel-photonic](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelDual.lean#L64) · Which four pairs determine a photonic measurement?
- [study:panel-minimum](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCriterion.lean#L136) · Can any three pairs identify the ideal four-level SIC?
- [study:panel-margin](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCriterion.lean#L75) · When is exact reconstruction stable?
- [study:panel-sensitivity](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCriterion.lean#L101) · How much accuracy do two more calibrated pairs buy?
- [study:panel-probe](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelRowBound.lean#L303) · A single probe state for the next order of calibration
- [study:cuts](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/JointRecordCuts.lean#L212) · One device for a whole panel of quantum records
- [study:phase](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PhaseContrast.lean#L79) · How far can a coherent sign gate move disagreement?

[Review 7 dossier reading IDs used in this area](#reading-applications).

## Registered conclusions

The ID opens the Lean source. Uses counts direct dependents in the exported proof graph. Search the [compiled statements](../../../kernel/conclusions.md) by ID for assumptions and limits.

| ID | Result | Uses |
| :-- | :-- | --: |
| [K.PHY.001](../../../formal/ddf-lean/DDF/Physics/PhysicalLawContingencyAndFineTuning.lean#L104) | Unique evolution need not select its law and parameter | 0 |
| [K.PHY.002](../../../formal/ddf-lean/DDF/Physics/PhysicalLawContingencyAndFineTuning.lean#L229) | Two calibrations give stability probabilities of one percent and ten percent | 0 |
| [K.PHY.003](../../../formal/ddf-lean/DDF/UnifiedReality/DomainSynthesisBridges/QuantumAndPhysicsBridge.lean#L638) | Positive average recession bounds elapsed proper time in the past patch | 0 |
| [K.PHY.004](../../../formal/ddf-lean/DDF/Physics/SpacetimeCausalityAndRelativity.lean#L292) | Lorentz boosts preserve and reflect strict causal precedence | 4 |
| [K.PHY.005](../../../formal/ddf-lean/DDF/Physics/NoetherSymmetryAndConservation.lean#L113) | An invariant family conserves its Noether charge | 1 |
| [K.PHY.006](../../../formal/ddf-lean/DDF/Physics/QuantumEntanglementAndBellInequality.lean#L83) | Finite local models satisfy the CHSH bound | 1 |
| [K.PHY.007](../../../formal/ddf-lean/DDF/Physics/QuantumEntanglementAndBellInequality.lean#L375) | Four singlet correlations rule out a finite local representation | 1 |
| [K.PHY.008](../../../formal/ddf-lean/DDF/Physics/QuantumEntanglementAndBellInequality.lean#L225) | A remote measurement choice preserves each local marginal | 1 |
| [K.PHY.009](../../../formal/ddf-lean/DDF/Physics/QuantumDecoherenceAndMeasurement.lean#L195) | A record of the reduced Bell state cannot recover its relative sign | 0 |
| [K.PHY.010](../../../formal/ddf-lean/DDF/Physics/ThermodynamicsEntropyAndArrowOfTime.lean#L79) | Strict entropy gain requires mixing unequal input masses | 0 |
| [K.PHY.011](../../../formal/ddf-lean/DDF/Physics/ThermodynamicsEntropyAndArrowOfTime.lean#L217) | The fair-bit reset has an exact isothermal heat threshold | 1 |
| [K.PHY.012](../../../formal/ddf-lean/DDF/Physics/ThermodynamicsEntropyAndArrowOfTime.lean#L336) | A strictly rising entropy path starts below its ceiling | 0 |
| [K.PHY.013](../../../formal/ddf-lean/DDF/Groundings/PhyslibCosmologyFLRWBridge.lean#L98) | Two successive scale samples recover Λ on the expanding de Sitter branch | 0 |
| [K.PHY.014](../../../formal/ddf-lean/DDF/Groundings/PhyslibCosmologyFLRWBridge.lean#L180) | Positive Hubble expansion bounds lookback under the strong energy condition | 0 |
| [K.PHY.015](../../../formal/ddf-lean/DDF/DeepReality/BGVGeodesicIncompleteness.lean#L525) | Positive averages on every past segment can coexist with unbounded proper time | 2 |
| [K.PHY.016](../../../formal/ddf-lean/DDF/DeepReality/GeneralRelativityCausalStructure.lean#L118) | Negative initial expansion gives a strict affine-length bound | 2 |
| [K.PHY.017](../../../formal/ddf-lean/DDF/Interop/MeasureTheoreticFineTuning.lean#L48) | There is no translation-invariant probability measure on the real line | 0 |
| [K.PHY.018](../../../formal/ddf-lean/DDF/Groundings/PhyslibRelativityCausalityBridge.lean#L146) | Every Lorentz transformation preserves the signed interval | 0 |
| [K.PHY.019](../../../formal/ddf-lean/DDF/Groundings/PhyslibClassicalMechanicsBridge.lean#L87) | Time and space translation symmetries conserve energy and directional momentum | 0 |
| [K.PHY.020](../../../formal/ddf-lean/DDF/Interop/ContinuousLyapunovDynamics.lean#L67) | The tilted quartic potential is nonincreasing along its gradient flow | 0 |
| [K.PHY.021](../../../formal/ddf-lean/DDF/Groundings/MathlibSpectralTheoremQuantumBridge.lean#L66) | Squared spectral amplitudes of a unit vector form a probability law | 0 |
| [K.PHY.022](../../../formal/ddf-lean/DDF/Groundings/PhyslibQuantumMechanicsBridge.lean#L139) | A specified commutator moment bounds the product of two standard deviations | 0 |
| [K.PHY.023](../../../formal/ddf-lean/DDF/Groundings/QuantumInfoEntanglementMeasurementBridge.lean#L207) | Local outcome probabilities are invariant under a change of remote measurement | 0 |
| [K.PHY.024](../../../formal/ddf-lean/DDF/Groundings/PhyslibStatisticalMechanicsBridge.lean#L196) | Erasing a Gibbs bit has an exact heat threshold even for unequal energy levels | 0 |
| [K.PHY.025](../../../formal/ddf-lean/DDF/DeepReality/NonEquilibriumFluctuationTheorems.lean#L116) | Mean work exceeds ΔF exactly when some positive-mass path has work different from ΔF | 0 |
| [K.PHY.026](../../../formal/ddf-lean/DDF/DeepReality/RenormalizationAndMultiscaleEmergence.lean#L268) | Different quartic interactions can yield the same limiting Hamiltonian | 0 |
| [K.PHY.027](../../../formal/ddf-lean/DDF/Extensions/FineTuningAndMeasureProblems.lean#L45) | Uncertainty about the prior gives an exact interval for the mass of a habitable window | 0 |
| [K.PHY.028](../../../formal/ddf-lean/DDF/Kernel/EmpiricalCalibrationFoundations.lean#L194) | Registered Planck, DESI DR2, and H0DN bounds prove disjoint 1-sigma Hubble intervals separated by 4.24 km/s/Mpc | 0 |
| [K.PHY.029](../../../formal/ddf-lean/DDF/Kernel/EmpiricalCalibrationFoundations.lean#L217) | Registered Adams (2019) bounds verify calibrated astrophysical habitability intervals and Weinberg's 500/729 prefactor | 0 |
| [K.PHY.030](../../../formal/ddf-lean/DDF/Kernel/EmpiricalCalibrationFoundations.lean#L245) | Registered Bell (2015) and Kirchmair (2009) lower bounds violate both local and non-contextual hidden-variable ceilings | 0 |
| [K.PHY.031](../../../formal/ddf-lean/DDF/FrontierDiscovery/GisinMassarCloningVsPointerBroadcasting.lean#L1383) | Decohered pointer broadcasting splits sharply from universal quantum state cloning | 0 |
| [K.PHY.032](../../../formal/ddf-lean/DDF/FrontierDiscovery/TriProbeHubbleSplitAndCPLEarlyInvariance.lean#L711) | Early CPL density limits and the sound-horizon obstruction for two local distance ladders | 0 |
| [K.PHY.033](../../../formal/ddf-lean/DDF/FrontierDiscovery/ThermalDetailedBalanceEigenDissipationFloor.lean#L458) | Thermal detailed balance imposes a positive dissipation floor on Eigen replication fidelity | 0 |
| [K.PHY.034](../../../formal/ddf-lean/DDF/FrontierDiscovery/GridPhaseSynchronizationAndFaultCurrent.lean#L1319) | Coupled phase-synchronization networks obey an exact endogenous Lyapunov dissipation law | 0 |
| [K.PHY.035](../../../formal/ddf-lean/DDF/FrontierDiscovery/InteriorBosonicEPNIAndDirichletToNeumannInversion.lean#L669) | Symmetric series conductivity is uniquely recovered from the boundary Dirichlet-to-Neumann map | 1 |
| [K.PHY.036](../../../formal/ddf-lean/DDF/Kernel/EmpiricalCalibrationExtended.lean#L256) | The Planck and SH0ES intervals are 4.10 km/s/Mpc apart, with CCHP tracers spanning the gap | 0 |
| [K.PHY.037](../../../formal/ddf-lean/DDF/Groundings/QuantumInfoEntropyDPIBridge.lean#L434) | Generalized Quantum Stein's Lemma unifies optimal asymptotic distinguishability with regularized resource relative entropy | 1 |
| [K.PHY.038](../../../formal/ddf-lean/DDF/Groundings/QuantumInfoEntropyDPIBridge.lean#L405) | Quantum Strong Subadditivity and weak monotonicity enforce strict monogamy of negative conditional entropy | 1 |
| [K.PHY.039](../../../formal/ddf-lean/DDF/Groundings/PhyslibClassicalMechanicsBridge.lean#L450) | Continuum-Regime Validity Ceiling proves continuous observables exit physical validity strictly before idealized blow-up | 1 |
| [K.PHY.040](../../../formal/ddf-lean/DDF/UnifiedReality/CrossLayerSpine/PhysicsToTheologyConstraints.lean#L283) | Physics, quantum contextuality, Hall recycling, and summability directly constrain bodily continuity, providence, grounding, and non-coercive petition | 2 |
| [K.PHY.041](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/EmpiricalRealDataCrossLayer.lean#L2330) | Nine exact-rational real-data cross-layer theorems calibrate ICU consciousness, Static-99R safeguarding, RL faking audits, 15-probe Hubble tension, SNAP opt-in walls, multi-hospital UCI triage, pedagogy, Synoptic dependence, and QEC heat floors | 0 |
| [K.PHY.042](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/RelativisticProvidenceAndEternity.lean#L443) | Relativistic spacelike time reversal separates complete-course spacetime plans from frame-invariant open-history rules and bounds timeless vs. temporal indexical states | 1 |
| [K.PHY.043](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/RelativityEternityIncarnationAndRivals.lean#L605) | Relativity-FLP separation, incarnate two-respects countdown, Minkowski tuning escape, rival eternity forcing, and 77/200 cosmological minimax | 1 |
| [K.PHY.044](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/ThreePlusOneRelativityAndHorizons.lean#L467) | 3+1D relativistic providence, 3-observer Andromeda split, open-ball transverse tuning, and Rindler/de Sitter horizon silence | 1 |
| [K.PHY.045](../../../formal/ddf-lean/DDF/FrontierDiscovery/CausalSetGlobalMinimalityAndFourEventInvariants.lean#L3774) | Exact global minimality hierarchy for bounded causal set reconstruction (unique for n <= 6, unique graded collision at n = 7, exact 5-invariant minimum at n = 8) | 1 |
| [K.PHY.046](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDimensionHomologyAndGroundingGL.lean#L2638) | Tri-invariant causal-set blindness (Trotter crown order dimension 2 vs. 3, Minkowski embeddability, cycle rank) paired with Grounding-as-GL (Aseity = present and box-bot, de Jongh-Sambin fixed points), L0..L3 vs. L4 bisimulation, and OrderedAccess undefinability | 1 |
| [K.PHY.047](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/ConwayKochenMonogamyAndNonSemialgebraicDPI.lean#L4228) | Exact 36/37 Conway-Kochen 31-ray weighted optimum, d = 2 vs. d >= 3 spectral threshold, CHSH = 4 signaling-mixture trap, 8-facet Fine tripartite locality, and DFZ 4-party non-semialgebraic oversight cone | 1 |
| [K.PHY.048](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/CurvedSpacetimeBernalSanchezProvidence.lean#L2664) | Curved globally hyperbolic Lorentzian spacetime splitting, inhomogeneous non-flat lapse, punctured Cauchy horizon breakdown, proper-time course non-anticipation, and three-class relativistic providence | 1 |
| [K.PHY.049](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/RaychaudhuriFocusingAndCovariantHorizonEntropy.lean#L1317) | Raychaudhuri null focusing, covariant de Sitter horizon entropy bounds, and bisimilar modal-panel focusing ceilings | 1 |
| [K.PHY.050](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumHorizonWaitingTimeAndVariational.lean#L1106) | Quantum horizon waiting-time duality, bisimilar-panel focusing ceiling, actual-cut horizon breaches, and bearer-shortfall hedge ladder | 1 |
| [K.PHY.051](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/OneHistoryQuantumContinuity.lean#L3171) | Exact 8-to-4 minimal real port compression, 2-port complex vs. 4-port real center separation, sharp incoherent noise bound min(e, 2 - e), and six OneHistory continuity bridges | 1 |

## Reading applications

Each row matches an explicit reading ID to its source binding. The application opens the dossier, and the reading ID opens the local explorer. Inspect the role before using this connection as evidence. [Test the decisions together](../text-to-logic/ALIGNMENT.md).

| Reading ID | Application | Binding role | Registered users |
| :-- | :-- | :-- | :-- |
| [R.ER.HEB11.GROUNDED_TRUST_EX_NIHILO](http://localhost:8765/explorer/library.html#R.ER.HEB11.GROUNDED_TRUST_EX_NIHILO) | [PHIL.CG.038:apply2](../../../docs/research/text-to-logic/overlays/dossiers/PHIL.CG.038.json) | thematic parallel | [K.PHY.015](../../../formal/ddf-lean/DDF/DeepReality/BGVGeodesicIncompleteness.lean#L525) |
| [R.ER.HEB11.INTELLIGIBLE_SUBSTRATE](http://localhost:8765/explorer/library.html#R.ER.HEB11.INTELLIGIBLE_SUBSTRATE) | [PHIL.CG.038:apply3](../../../docs/research/text-to-logic/overlays/dossiers/PHIL.CG.038.json) | thematic parallel | [K.PHY.015](../../../formal/ddf-lean/DDF/DeepReality/BGVGeodesicIncompleteness.lean#L525) |
| [R.HISX.ALGHAZALI.TAHAFUT.CUSTOMARY_CAUSES](http://localhost:8765/explorer/library.html#R.HISX.ALGHAZALI.TAHAFUT.CUSTOMARY_CAUSES) | [PHIL.CG.018:apply2](../../../docs/research/text-to-logic/overlays/dossiers/PHIL.CG.018.json) | thematic parallel | [K.PHY.019](../../../formal/ddf-lean/DDF/Groundings/PhyslibClassicalMechanicsBridge.lean#L87) |
| [R.HISX.BASIL.HEX.BEGINNING_OF_TIME](http://localhost:8765/explorer/library.html#R.HISX.BASIL.HEX.BEGINNING_OF_TIME) | [PHIL.PLW.022:apply1](../../../docs/research/text-to-logic/overlays/dossiers/PHIL.PLW.022.json) | thematic parallel | [K.PHY.014](../../../formal/ddf-lean/DDF/Groundings/PhyslibCosmologyFLRWBridge.lean#L180) |
| [R.HISX.PLATO.TIMAEUS.BENEVOLENT_CRAFT](http://localhost:8765/explorer/library.html#R.HISX.PLATO.TIMAEUS.BENEVOLENT_CRAFT) | [PHIL.PLW.021:apply2](../../../docs/research/text-to-logic/overlays/dossiers/PHIL.PLW.021.json) | thematic parallel | [K.PHY.017](../../../formal/ddf-lean/DDF/Interop/MeasureTheoreticFineTuning.lean#L48) |
| [R.OT.GEN.1.1-3.EX_NIHILO](http://localhost:8765/explorer/library.html#R.OT.GEN.1.1-3.EX_NIHILO) | [PHIL.CG.001:apply3](../../../docs/research/text-to-logic/overlays/dossiers/PHIL.CG.001.json) | thematic parallel | [K.PHY.014](../../../formal/ddf-lean/DDF/Groundings/PhyslibCosmologyFLRWBridge.lean#L180) |
| [R.OT.GEN.1.1-3.ORDERING](http://localhost:8765/explorer/library.html#R.OT.GEN.1.1-3.ORDERING) | [PHIL.CG.001:apply2](../../../docs/research/text-to-logic/overlays/dossiers/PHIL.CG.001.json) | thematic parallel | [K.PHY.014](../../../formal/ddf-lean/DDF/Groundings/PhyslibCosmologyFLRWBridge.lean#L180) |
