# When does grounding determine a unique source?

**Can a local condition rule out a second source, even along an infinite chain?**

The fixed-point equation selects a set. Even when that set is unique, it can contain several sources. The paper identifies what prevents a proposed source from reaching every point. [Continue with the study of aseity](../../docs/research/theology/README.md).

[Read the paper](paper.pdf) · [TeX source](main.tex) · [Cite](../CITATIONS.bib) · [All papers](../README.md)

## Abstract

A unique solution of a grounding equation can select several sources. Conversely, a population can have exactly one ungrounded member while the equation has no solution. Fix a root in a connected population closed under predecessors. Mark every descendant with an immediate predecessor outside the root's reach. We prove that the proposed singleton fails exactly when an immediate fork across this boundary has no common ancestor or an infinite descent visits marked points indefinitely. If all such forks join, one valuation of Löb's formula tests the singleton. We also locate a limit of first-order description in the language of immediate priority and the named root. Local joining suffices within undirected distance two of the root. At distance bound three, two countable acyclic structures agree on every first-order sentence and give opposite answers, even with a unique root and uniformly short joins. Separate models specify what further premises imply necessary residence, which population changes a modal observer can detect and how far forecasts sharing a baseline can diverge.

## Results

* Given a root in a connected population closed under predecessors, its singleton fails the equation precisely when a mixed fork has no common ancestor or a descent visits marked points indefinitely. After excluding the first obstruction, a single valuation of Löb's formula tests the second.
* If every immediate fork joins, undirected distance at most two from the root forces universal reachability. At distance bound three, countable acyclic structures with the same complete first-order theory can disagree even with a unique named root, at most two predecessors and joins within two steps per branch. This compactness proof is a written extension outside the Lean index.
* A fixed population admits a solution exactly when its present minima cover it. Under backward preservation and coverage, a nonempty population has exactly one root if and only if it is connected and confluent. Local joining alone allows either two selected roots or just one root and no solution.
* Finite well-founded priority, reversed-frame Löb validity, absence of nonempty internal maintenance, and vanishing of every supported clearing are equivalent. Backward preservation, connectedness, and local joining identify a unique present root under well-foundedness and actual inhabitation.
* Five of sixteen profiles are realizable. Exactly two allow a common Godlike individual and contingent actual creation. For the ordered profile with both gain and loss, the minimal cardinal budgets are (2,3) and (3,2).
* Creature-presence bisimulation preserves L0 through L3 and allows opposite L4 verdicts. A surjective parity bounded morphism shows that antisymmetry is modally undefinable even among reflexive transitive frames.
* A positive reserve of weight w gives the sharp bound −ln(w) at every positive Rényi order, including infinity. The scalar harmonic deadline bounds the first event crossing. With strictly positive conditional stay probabilities, indefinite non-settlement has positive probability exactly when the hazards are summable.

## Formal statements

* [DDF.Hinges.FreeRefusalVsRestorativeGraceHinge](../../formal/ddf-lean/DDF/Hinges/FreeRefusalVsRestorativeGraceHinge.lean)
* [DDF.Groundings.FoundationModalProvabilityBridge](../../formal/ddf-lean/DDF/Groundings/FoundationModalProvabilityBridge.lean)
* [DDF.Meta.ModalCollapseMasterTaxonomy](../../formal/ddf-lean/DDF/Meta/ModalCollapseMasterTaxonomy.lean)
* [DDF.UnifiedReality.MindBioAndFormation.ShiftedPacBayesGoodhartAndClinicalShift](../../formal/ddf-lean/DDF/UnifiedReality/MindBioAndFormation/ShiftedPacBayesGoodhartAndClinicalShift.lean)
* [DDF.UnifiedReality.MetaphysicsAndTheology.FarkasSilhouetteEngineConleyAndPeierls](../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/FarkasSilhouetteEngineConleyAndPeierls.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDimensionHomologyAndGroundingGL.lean)
* [DDF.UnifiedReality.MetaphysicsAndTheology.GLAseityAutopoiesisHodgeCantillon](../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/GLAseityAutopoiesisHodgeCantillon.lean)
* [DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling](../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/FourPillarsAndSharedBudgetCoupling.lean)
* [DDF.UnifiedReality.MetaphysicsAndTheology.GLCooperationAutopoiesisAndAseity](../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/GLCooperationAutopoiesisAndAseity.lean)
* [DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse](../../formal/ddf-lean/DDF/FrontierDiscovery/QuantifiedModalOntologyAndHigherOrderCollapse.lean)
* [DDF.Reality.AseityCoverage](../../formal/ddf-lean/DDF/Reality/AseityCoverage.lean)
