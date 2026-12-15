-- Layer 1: Core shared mathematical engines (modal logic, probability, causal
-- graphs, affine dynamics, matching, channels, common shocks, flows, coalitions).
import DDF.Foundations

-- Layers 2 to 10: Standalone domain mathematics (physics through theology).
import DDF.Physics
import DDF.MindAndLanguage
import DDF.CorruptionAndFormation
import DDF.History
import DDF.Biology
import DDF.Economics
import DDF.LawAndEthics
import DDF.Epistemics
import DDF.Theology

-- Layers 11 to 13: External library adapters, official Mathlib/Physlib/Cslib
-- groundings, and deep mathematical theorems (BGV, BFT, differential privacy).
import DDF.Interop
import DDF.Groundings
import DDF.DeepReality

-- Layers 14 to 15: The five governing open Hinges and the frontier discovery modules.
import DDF.Hinges
import DDF.FrontierDiscovery
import DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery

-- Layers 16 to 20: One-Reality architecture, meta-theorems, 20 steelmanned
-- rival worldviews, extensions, and cross-stratum grand syntheses.
import DDF.Reality
import DDF.Meta
import DDF.Rivals
import DDF.Extensions
import DDF.UnifiedReality

-- Cross-layer historical syntheses (H-5 through H-8), imported after
-- `DDF.UnifiedReality` to preserve strict Layer-5 acyclicity of `DDF.History`.
import DDF.History.AncientNearEasternCovenantLawAndJubileeComparison
import DDF.History.SecondTempleJudaismMonotheismAndApocalypticContext
import DDF.History.EarlyChurchCreedalAnchoringAndMultiStreamWitness
import DDF.History.ComparativeInstitutionalEvolutionAndCivilizationalResilience

-- Layers 21 to 22: Primary input registries (`DDF.Sources`) and executable
-- Source-to-Conclusion compiler, philology gate, and Christian traditions matrix.
import DDF.Sources
import DDF.Kernel
import DDF.Kernel.TextLogicBridge

-- Layers 23 to 24: High-level domain wrappers and the Twelve Lives concrete witness.
import DDF.Domains
import DDF.TwelveLives

-- These cross-layer studies depend on the modal and grounding developments.
-- Keep their imports out of the earlier Reality layer's notation environment.
import DDF.Reality.AseityCoverage
import DDF.Reality.FullnessAndGift
import DDF.Reality.GroundingObservations
import DDF.Reality.GroundingIncidence
import DDF.Reality.GroundingReconstruction
import DDF.Reality.GroundingWeights
import DDF.Reality.SourceDiscrimination
import DDF.Reality.SwitchSeparation

/-!
# Top-Level Entry Point for the DDF Standalone Lean 4 Formal Suite (`DDF.lean`)

This file is the single umbrella root that re-exports all 24 domain, reality,
hinge, source, and kernel layers of the Divine Design Framework (DDF) formal
verification suite. Every module reachable from here is audited at compile time
(`DDF.Audit`) and at runtime (`lake exe ddf_audit`) to verify:

1. Zero `sorry` or `admit` proof placeholders.
2. Zero custom global `axiom` declarations (only Lean's standard logical
   foundations `propext`, `Classical.choice`, and `Quot.sound`).
3. Zero orphan modules and zero book/manuscript prose leakage into the
   standalone layers.

## Recommended Reading Order for Humans

If you are opening this repository for the first time, read in this order:

1. **Inputs (`DDF.Sources`):** Primary data registries (`DDF/Sources/Schema.lean`)
   storing original-language Scripture anchors, empirical studies with exact
   rational intervals, historical/patristic texts, explicit modeling premises,
   and multi-sided interpretive `ReadingOption` tags.
2. **Stage 1 Philology & Reading Bridge (`DDF.Kernel`):** Original-language
   philology dossiers (`DDF/Kernel/PhilologySchema.lean`, `PhilologyLattice.lean`)
   that rule out grammatically impossible readings BEFORE any Hinge runs, plus
   `ReadingBridge.lean` which explicitly maps text readings to executable
   parameters.
3. **One-Reality Architecture (`DDF.Reality`) & Frontier Groundings (`DDF.Groundings`):**
   The 11-rung `CanonicalPurposeTower`, `AxiomOfPurposeModelTheory` (Postulates
   N, R, and C), `TypedBridgeConstitution` (including the certified UCI Heart
   Disease clinical bridge `BRG.EMP.01` with worldview `BF = none`),
   `InverseDivinitySolver`, `SilhouetteIdentifiability`, `PublicTranslationAndDiscernmentGates`,
   `SupernaturalInterfacesAndBudget`, and verified `Physlib`/`QuantumInfo`
   groundings (Generalized Quantum Stein's Lemma, Strong Subadditivity and
   Monogamy, Degradable Channel Order, Continuum-Regime Validity Ceiling, and
   Finite-vs-Infinite Algebraic Law Separation).
4. **The Five Governing Hinges (`DDF.Hinges` + `DDF.FrontierDiscovery`):**
   The exact philosophical and evidential decision boundaries that Lean proves
   cannot be closed without explicit non-formal premises.
5. **Executable Kernel & Outputs (`DDF.Kernel.LogicEngine`, `Compiler.lean`):**
   Compiles reading lists into 13-axis non-competitive profile verdicts,
   sensitivity tables, Christian traditions history, and human-readable reports
   in `kernel/`.
-/
