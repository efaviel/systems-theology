# Local ascent for Kemeny’s constant on threshold graphs

**Can a single extra move rescue a search that would otherwise stall?**

The search can stop below the optimum even on five vertices. The paper gives a single extra move and proves that every strictly improving walk using the enlarged set reaches the optimum. [Check the equality argument](KemenyEquality.lean) in the main Lean project.

[Read the paper](paper.pdf) · [TeX source](main.tex) · [Cite](../CITATIONS.bib) · [All papers](../README.md)

## Abstract

For the simple random walk on the threshold graph with creation code 00101, flipping any single interior bit decreases Kemeny's constant. Swapping the first one with the preceding zero increases the constant by 1/8. We prove that adjoining this one candidate to the single-bit moves suffices to maximize Kemeny's constant over connected threshold graphs of every order n ≥ 4. The swap is available whenever it preserves the boundary bits. Every maximal sequence of strictly improving moves ends at a global maximizer, regardless of the choices along the way. Prefix and suffix sums evaluate all candidate gains in O(n) rational operations per step. The proof pairs two possible moves so that their dependence on the remaining suffix cancels. We give a Lean verification of the ascent theorem and a creation-code proof of the known pineapple classification. We also determine how rounding the optimal clique size affects the maximum. The scaled residual has limiting law U(1−U) for U uniform on [0,1]. Through order N, the uniform distance between the empirical and limiting distribution functions is cN^(−1/4)+O(N^(−1/2)), where we determine c exactly and obtain c ≈ 3.18321.

## Results

* Every maximal strictly improving walk using interior flips and the legal left swap of the first one reaches a global maximum. On five vertices the swap gains 1/8 where every flip loses.
* Prefix and suffix sums evaluate the entire neighborhood in O(n) rational operations per step. This written result gives no polynomial bound on the number of steps.
* The scaled residual converges in distribution to U(1−U) for U uniform on [0,1]. The written proof gives a uniform error profile and a leading coefficient of approximately 3.18321 multiplying N^(−1/4).
* The Lean proof reproduces the known pineapple classification, the sole tie at order 21, and the exact rounding formula for n ≥ 247 including its failure at 246.

## Formal statements

* [DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Kemeny](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/Kemeny.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Pair](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KLocal/Pair.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.ZeroPositions](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KLocal/ZeroPositions.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianAscent](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KContinuum/MedianAscent.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianVerified](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KLocal/MedianVerified.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Checked](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/Checked.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.RefinedRank](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KLocal/RefinedRank.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.FiniteRange](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KDelta/FiniteRange.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.Exceptions](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/Predictions/Exceptions.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.SmallFour](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/Predictions/SmallFour.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.SmallHead](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KDelta/SmallHead.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianSingle](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KContinuum/MedianSingle.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianReplay](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KProof/MedianReplay.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.FirstGap](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/FirstGap.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.Head](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/Core/Head.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.Preserve](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/Core/Preserve.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallRows](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KContinuum/SmallRows.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GreedyPath](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KContinuum/GreedyPath.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.SharpMoves](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/SharpMoves.lean)
