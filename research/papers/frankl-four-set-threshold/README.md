# The Frankl-complete threshold for four-sets

**How many four-sets force a frequent element?**

The threshold grows as one quarter of the square of the ground-set size, up to a linear error. [Build the independent Lean project](FourSetProof/README.md) or [inspect the statements](FourSetProof/FourSetResults.lean). This result concerns a specific forcing question for four-sets.

[Read the paper](paper.pdf) · [TeX source](main.tex) · [Cite](../CITATIONS.bib) · [All papers](../README.md)

## Abstract

How many distinct four-sets on n points guarantee that in every finite union-closed extension some point of the original family occurs in at least half the members? We prove that the threshold is n²/4 + O(n), answering the four-set case of a limit question of Liu. The factor 1/4 comes from a packing. We order the points of a non-forcing family and discard O(n) sets. Each remaining set receives two pairs of its own points, both ending at its last point, with no pair used twice. A family within O(n) of the threshold therefore uses all but O(n) pairs. The same order controls every induced prefix and bounds the point degrees from both sides with linear total error. We give finite certificates and a formalization of the counting argument in Lean 4.

## Results

* The ratio FC(4,n)/n² tends to 1/4 with absolute error O(1/n).
* After O(n) deletions, every remaining set receives two pairs meeting at its last point, with no pair assigned twice.
* In a near-extremal family, the number of sets ending at position j differs from j/2 by O(n) in total absolute error over all positions.
* Point degrees lie between n − 1 − j/2 and 2(n − 1) − 3j/2 up to O(n) total error. The ordered-block construction approaches both bounds within a constant.

## Formal statements

* [DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/OpenCombinatoricsCausalDecksAndKemeny.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.Quadratic](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCAsym/Quadratic.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.PairDegree](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCProjection/PairDegree.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.EveryCore](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCAsym/EveryCore.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RootedDegree](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCDesign/RootedDegree.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RootedStars](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCDesign/RootedStars.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.DeckGraphs.LongPathScore](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/DeckGraphs/LongPathScore.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.ResidualCases](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCDesign/ResidualCases.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.AmbientCaps](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCPositive/AmbientCaps.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ExceptionalCounts](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCProjection/ExceptionalCounts.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.LocalCharge](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCProjection/LocalCharge.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.QuarterBound](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCProjection/QuarterBound.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.Quarter](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCProjection/Quarter.lean)
