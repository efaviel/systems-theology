# The Frankl-complete threshold for four-sets

**How many four-sets force a frequent element?**

The threshold grows as one quarter of the square of the ground-set size, up to a linear error. [Build the independent Lean project](FourSetProof/README.md) or [inspect the statements](FourSetProof/FourSetResults.lean). This result concerns a specific forcing question for four-sets.

[Read the paper](paper.pdf) · [TeX source](main.tex) · [Hexagon 2612.13118](https://hexagonmath.org/2612.13118v1) · [aiXiv 2612.13298](https://aixiv.online/abs/2612.13298) · [Cite](../CITATIONS.bib) · [All papers](../README.md)

**First posted 13 December 2026. Revised 31 December 2026.**

The [follow-up paper](../frankl-four-sets/README.md) gives the exact threshold for every $n\ge5$ and classifies all extremal families.

## Abstract

How many four-element subsets of an n-point set force every finite union-closed extension to have a point of the original support in at least half its members? We prove that the threshold is n²/4+O(n), matching the leading term in Liu's lower bound. The upper bound comes from a packing. In any family that fails to force such a point, we can order the points and discard O(n) sets so that each remaining set receives two of its own pairs meeting at its last point. No pair is used twice. For families within O(n) of the threshold, the numbers of sets ending at successive positions j differ from j/2 by O(n) in total absolute error. This controls every prefix of the order and gives two-sided bounds on point degrees. We supply finite certificates and a Lean 4 proof of the threshold and the last-point estimate.

## Results

* The ratio FC(4,n)/n² tends to 1/4 with absolute error O(1/n).
* After O(n) deletions, every remaining set receives two pairs meeting at its last point, with no pair assigned twice.
* At every odd position at least one pair is unused. In particular the packing leaves at least ⌊n/2⌋ pairs unused.
* In a near-extremal family, the number of sets ending at position j differs from j/2 by O(n) in total absolute error over all positions.
* Point degrees lie between n − 1 − j/2 and 2(n − 1) − 3j/2 up to O(n) total error. The ordered-block construction approaches both bounds within a constant.

## Reproduce the checks

Use Python 3.10 or later in this directory. The [integer checker](check_four_set_tables.py) reads the two printed tables and decodes their certificates in the Lean sources. It uses the standard library and does not require Lean.

```powershell
python -B check_four_set_tables.py
```

The expected totals are 17 patterns, 3,387 cone terms, 2,848 coefficient checks, 206 terminal branches and 14,131 transfers. Follow the [standalone build instructions](FourSetProof/README.md) to check the Lean proofs. The [recorded output](Proof-dependencies.txt) includes 27 declarations. Section 7 of the paper explains which steps are written deductions.

## Subsequent work

[Liu’s December revision](https://hexagonmath.org/2612.04284v2) discusses the four-set threshold in Section 7. Long gives a [smaller linear error](https://github.com/long-mathematics/frankl-union-closed-sets/tree/09ef5b942317672d2e838a005f86a8cf27b3e0f5/research/four-sets) and uses the seventeen configurations in a [higher-rank argument](https://hexagonmath.org/2612.04927v3). Those later bounds are separate from the Lean results here.

## Where an independent check would help

* [Check the quantifiers](main.tex#L123). A witness must be a point of the original family. An extension may use additional points. A stable test need contain neither the empty set nor every generator. Does the separation argument cover all these cases?
* [Check the finite certificates](main.tex#L459). Reconstruct the two membership inequalities before looking at the certificate. In particular, check the extra unit required when the test is nonempty and omits the empty set.
* [Check the packing](main.tex#L379). Follow a pair to its last endpoint. Can two sets be assigned that same pair? Then total the discarded sets across all endpoints. The asymptotic conclusion needs a linear bound on this total.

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
