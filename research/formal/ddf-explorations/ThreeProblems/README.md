# Three problems in finite combinatorics

The [main Lean library](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/) contains the shared theorems. Use the examples below to test a conjecture or change a finite search.

| Question | Start in production | Continue here |
| :--- | :--- | :--- |
| Which moves guarantee ascent to a global maximum? | [Single flips and one possible swap](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/SharpMoves.lean) cover every canonical connected threshold code at every order from four onward. | [Exact calculator](KSearch/SharpMoves.py) and [proof by runs](Core/Kemeny.tex) |
| How many four-sets force a frequent point? | [Quadratic growth](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCAsym/Quadratic.lean) and [positivity of all listed survivors](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCPositive/Survivors.lean) | [Ten-point enumeration](FCSearch/TwentyProof.tex) and [quarter-limit replay](FCProjection/Quarter.lean) |
| How small can indistinguishable causal orders be? | [Exact four-card minimum](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckFour/Exact.lean) and [limiting ratio](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckPaths/FoldAsymptotic.lean) | [Five-card reconstruction](Core/FiveDeck.tex) and [seventeen-event reduction](CompactN9.lean) |

## Find a source or a shared proof

Run [catalog.py](catalog.py) from this directory with Python 3.10+ and Git. The default view counts files by area and kind. A path fragment or filter lists matching files. Add `--json` for structured results.

```powershell
Set-Location research/formal/ddf-explorations/ThreeProblems
python -I -B .\catalog.py --check
python -I -B .\catalog.py --area kemeny --paired Small
python -I -B .\catalog.py --area frankl --kind data
python -I -B .\catalog.py --area decks --kind paper
python -I -B .\catalog.py --uses Core.FiveTests
```

- **Area** groups files under `kemeny`, `frankl`, `decks` or `shared`. Mixed directories retain their original import paths. For example, [long-path scores](DeckGraphs/LongPathScore.md) in `DeckGraphs` belong to Frankl forcing.
- **Kind** distinguishes Lean sources (`lean`), TeX manuscripts and fragments (`paper`), Markdown and text notes (`note`), PowerShell entry points (`script`), programs and headers (`code`) and tables or archives (`data`).
- **Paired** links 95 Kemeny, 65 Frankl and 46 deck paths to their production counterparts. A matching path establishes provenance only. Imports, namespaces, declarations and proof text can differ. The 47th deck module combines the [two-ended reversal argument](Core/TwoByTwoOptimal.lean) and related [geometry](FastChiral/SharpFourGeometry.lean) in [FiveCardReversal](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/FiveCardReversal.lean).

`--check` checks local Lean import names and cycles, DDF source paths, local Markdown file links, Frankl subject and weight tables, and the declared five-card batch ranges. It reads the checkout, including new nonignored files. It does not run Lean, validate proof terms or establish census completeness.

## Kemeny ascent on threshold graphs

A canonical threshold code begins with `0`. Its final `1` guarantees a connected graph. For order $n \ge 4$, [the single-bit theorem](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/Kemeny.lean) resolves the `01` prefix class. [SharpMoves](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/SharpMoves.lean) extends the search to all canonical connected codes by adding at most one candidate.

1. Consider every flip except at the two endpoints.
2. If the first `1` has at least two preceding zeros and is not the last bit, also consider swapping it with its immediate left neighbor.
3. Take any strict increase. Stop when none exists.

**Why it works.** For a code beginning with `01`, the [greedy path definitions](KContinuum/GreedyPath.lean) and [production classification](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean) compare terminal codes with all connected codes of the same order. For an initial run of at least two zeros followed by a nonterminal one, [the weighted gain identity](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean) forces one of the two edits `01 → 10` or `01 → 11` at that first boundary to improve. A star improves by flipping bit 1, counting from zero. Every strict step reduces the number of words with higher score.

The production theorems `terminal_iff_global`, `improving_wf` and `optimal_path` give global optimality, termination and reachability. At every suboptimal word with no improving single flip, `escape` identifies a unique permitted swap. In `sharp_five`, the score of `00101` is $85/24$. Its three interior flips lose $1/24$, $1/24$ and $11/40$ respectively. The swap to `01001` gains $1/8$.

```powershell
python -I -B .\KSearch\SharpMoves.py --word 00101
python -I -B .\KSearch\SharpMoves.py --through 18
```

[The calculator](KSearch/SharpMoves.py) prints exact rational gains and takes the first greatest-gain move on a tie. The survey found one suboptimal single-flip trap, `00101`, among 131,068 canonical connected words of orders 4 through 18. It independently cross-checks every score through order eight by rational matrix inversion. Whether other single-flip traps exist at higher orders remains a separate question.

For the original proof by runs, follow [median deletion](KLocal/Median.lean), the [long initial run](KProof/LargeHead.tex) and [small ranks](Core/SmallCodes.lean) into the [final assembly](KSearch/Kemeny.lean).

## Frankl forcing by four-sets

Here $FC(4,n)$ concerns distinct four-subsets of an $n$-point set. A forcing family guarantees that some original point occurs in at least half the members of every finite union-closed extension, even if the extension introduces other points.

### Ten points

1. The [nineteen-block witness](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean) gives the production lower bound $20 \le FC(4,10)$.
2. The [catalogue argument](FCExact/CatalogueProof.tex) and [external replay](VerifyFrankl.ps1) supply the upper-bound route to equality. Deleting a least-degree point splits the search into degrees 5, 6, 7 and 8, leaving 62, 8, 1 and 4 types respectively. The four archives contain those 75 twenty-block targets and two additional twenty-one-block targets. [NineCover](FCDual/NineCover.py) checks this distinction.
3. [Production subjects](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCPositive/Subjects.lean) counts 75 distinct targets. Positivity uses 13 nine-point patterns. To conclude equality entirely in Lean, the enumeration must also cover every possible deficient family. Inspect [the screening hypotheses](FCSearch/Twenty.lean) or [the alternative seed and regularity premises](FCSearch/PairedSeed.lean). Follow the [eight-point seed](FCSeedEight/Seed.lean), [nine-point extensions](FCNineCover/README.md) and [regular case](FCRegular/RegularProof.md) for their inputs.

The [anchor census](FCAnchors/Census.md) uses the 357-row [published weights](FCAnchors/Weights9.txt) and [witness archive](FCAnchors/Witnesses.json.gz). The old duplicate `FCAnchors/PositiveWeights.txt` has been consolidated into that table. [Portfolio](FCAnchors/Portfolio.py) writes trial weights under its local `.build`. The [dual weights](FCDual/Weights9.txt) are a separate input.

### Leading coefficient

The [complete proof](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCProjection/Quarter.lean) proves the quarter limit using [ranked cleanup](FCProjection/RankedCleanup.lean), [residual cases](FCDesign/ResidualCases.lean), [caps](FCPositive/AmbientCaps.lean) and [the count](FCProjection/QuarterBound.lean). Compare the [conditional estimate](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCAsym/QuarterLimit.lean) and [written argument](Core/Quarter.tex). Both `nonfc_quarter` and `fcFour_tendsto_quarter` use only standard Lean foundations. See [the coefficient and finite estimate](../../../docs/research/math/README.md#what-the-quarter-means) for the distinction between an asymptotic limit and a finite threshold.

### Kernel replay of the quarter limit

After preparing the Frankl imports, the four missing local objects were compiled with warnings treated as errors. The endpoint uses the other 80 existing local objects. [ReplayKernel.ps1](ReplayKernel.ps1) then loaded only the external imports as its starting environment and replayed the local objects in dependency order with Lean's `Kernel.Environment.replay`. The kernel accepted 2,085 entries including 1,333 theorem entries across all 84 objects. The replay skipped 23 unsafe or partial constants, which that API excludes. The two endpoint axiom checks above are separate.

From this directory use these native PowerShell commands. If a complete local cache already exists, the third command refreshes the setup file for the final command. The second command is the slower option that rebuilds all 84 local files from source.

```powershell
.\ReplayLean.ps1 -Modules FCProjection.Quarter
.\Check.ps1 FCProjection\Quarter.lean -Emit -Strict
.\ReplayKernel.ps1 -Module FCProjection.Quarter
```

A kernel replay checks stored declarations. Rebuild from source after changing a proof or dependency.

## Causal decks and reconstruction

$N_k$ is the first size of a pair of bounded causal orders with the same five invariants and all induced decks through size $k$, inequivalent even up to reversal. $N_k^{\mathrm{conn}}$ also requires connected interiors.

| Result | Scope and next step |
| :--- | :--- |
| Four cards and large budgets | Production proves $N_4=N_4^{\mathrm{conn}}=10$ and both minimum-to-budget ratios tend to one. See [quantitative rates](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckPaths/FoldRate.lean). |
| Five cards | The [exploration proof](Core/FiveExact.lean) gives $N_5=N_5^{\mathrm{conn}}=12$. The single directed five-deck already reconstructs every bounded order of size 5 through 11. |
| Nine cards | The [connected witness](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckGraphs/Collisions.lean) gives an upper bound of 18. [One-event extension](Core/SeventeenReduction.lean) reduces equality of both minima with 18 to excluding a surviving pair at 17. That exclusion remains open here. |

[remaining_iff](Core/SeventeenRemaining.lean) leaves two alternatives. One requires a bounded pair of size 12 through 17. The other requires a non-self-dual order of size 10 through 14 with a reversal-invariant nine-deck. The narrower ranges in `remaining_with_ten` require [ten-point reconstruction](Core/McKayEndpoint.lean). The [seven-by-seven incidence search](Core/SevenBySeven.lean) concerns the fourteen-point height-two reversal branch only. The [census notes](DeckCensus/NineSweep.tex) describe finite searches.

### What a single five-deck determines

A card is the induced strict order on an unlabelled five-subset. Retain its direction and multiplicity. The comparisons below are between orders of the same size with at least five points. A bounded order has a least and a greatest point. A collision here excludes isomorphism in either direction.

| Data | Directed reconstruction for every order | A collision exists at every size | Lean result |
| :--- | :--- | :--- | :--- |
| Five-deck of an arbitrary strict order | 5 through 9 | 10 onward | `bare_ordinary_five`, `ordinary_iff` |
| Five-deck of a bounded order | 5 through 11 | 12 onward | `bare_five`, `reduced_iff` |
| Bounded order, all five invariants and all decks through five | 5 through 11 | 12 onward, even with connected interiors | `exact_five`, `collision_iff`, `connected_iff` |

Read [the three-page argument](Core/FiveDeck.tex) alongside [the thresholds](Core/FiveExact.lean) and [the full size ranges](Core/FiveSpectrum.lean). The namespace is `ThreeProblems.FiveOrder`. The result belongs to the exploration library. The [production reversal theorem](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/FiveCardReversal.lean) concerns a restricted class with two minima, two maxima and no four-chain.

1. **Recover four scores.** The [rooted count](Core/DeckPower.lean) proves that the single directed $k$-deck determines $\sum_x (a+b\,\mathrm{out}(x)+c\,\mathrm{in}(x))^d$ for natural coefficients and $d<k$. A root and four samples fit on five points. Replacing the earlier fifth power by a fourth removes the degree-profile premise. [Three further scores](Core/FiveSeparation.lean) use directed edges, ordered pairs and individual cards. The earlier `fastD` and `classify` signatures still work for fifth-power inputs.
2. **Verify coverage and separation.** The [coverage proof](DeckFour/FiveCoverNotes.txt) removes a point with largest strict past, then checks all eligible down-set extensions. [Prefix intervals](Core/FivePrefix.lean) prove separation by recomputing just enough of each rank key to place the complete keys in disjoint intervals. The first three scores leave [ten tied pairs](DeckGraphs/PairVerdict.txt) among the 183,231 nine-point interiors. The fourth score distinguishes all ten.
3. **Descend by two.** For bounded orders on 10 and 11 points the four scores force directed isomorphism. [Adding two bounds](DeckLocal/DeletionKelly.lean) to each of two arbitrary orders preserves equality of the five-deck. An isomorphism cancels those bounds. [Iteration](Core/FiveConsequences.lean) reaches every ordinary size from five through nine. The same lower bounds work for a larger single deck when it is nonempty.
4. **Attain the thresholds.** [`sharp_witness`](Core/FiveConsequences.lean) specializes the [two-row construction](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean) to 12 events. Deleting both bounds gives a 10-event pair. For either pair the difference of the six-card comparison polynomials is $X^4(1-X)^5$. Counting cards with an even number of comparisons gives 84 versus 100 on the interiors and 424 versus 440 with bounds. Reversal preserves this count. The [one-event extension](Core/CollisionExtension.lean) gives a connected collision at every larger bounded size.

### Reproduce the five-card result

For a quick independent calculation use `python -I -B .\catalog.py --check-decks` with Clang++ on the path. [FiveDeckAudit.py](Core/FiveDeckAudit.py) enumerates all triangular masks through size six and reads the deposited coverage rows for seven through nine. It canonicalizes cards under all 120 permutations and counts the complete directed decks without using the four scores. It found 63, 318, 2,045, 16,999 and 183,231 distinct decks respectively, one per row. It also checks both sharp pairs, interior connectivity and the signed six-card polynomial. [DeckFiveTables.py](Core/DeckFiveTables.py) then rebuilds [the C++ generator](Core/DeckFiveMoment.cpp) and compares both rank tables without rewriting the Lean sources. The independent count shares the larger input tables. Lean supplies their coverage argument.

For a full source rebuild with PowerShell 7, run the following from this directory. The first replay covers 89 shared prerequisites. [ReplayFiveParts.ps1](Core/ReplayFiveParts.ps1) checks all 99 independent batches and the two aggregate proofs. The final two commands check the endpoints. Use fewer workers on a smaller machine.

```powershell
.\ReplayLean.ps1 -Modules Core.FiveConsequences,Core.CollisionExtension
.\Core\ReplayFiveParts.ps1 -Workers 7
.\Check.ps1 Core\FiveExact.lean -Emit -Strict
.\Check.ps1 Core\FiveSpectrum.lean -Emit -Strict
```

To continue an interrupted calculation, use `-Resume -PlanOnly` on the batch script to list pending work, then `-Resume` to continue. Rebuild the prerequisites if you change libraries.

The two aggregate theorems and `all_rows` use `propext` and `Quot.sound`. The reconstruction and collision endpoints also use `Classical.choice`.

Separate kernel replays covered the scoring and extension dependencies. `Core.FiveSeparation` replayed 1,471 declarations including 283 theorems in 22 local objects and skipped nine unsafe or partial constants. `Core.CollisionExtension` replayed 774 declarations including 621 theorems in 38 local objects without skips. These two checks overlap. The 192-object `Core.FiveSpectrum` closure has not had a second complete kernel replay in this run.

```powershell
.\ReplayKernel.ps1 -Module Core.FiveSeparation
.\ReplayKernel.ps1 -Module Core.CollisionExtension
```

## Replay a result

The augmented Kemeny proof uses current production imports directly. From [formal/ddf-lean](../../ddf-lean/), run `lake build DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.SharpMoves`. Its only Lean source is the [production module](../../ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/SharpMoves.lean).

For the independent study modules, PowerShell 7 can plan the local dependency order without invoking Lean. Inspect the plan first, especially for generated batches.

```powershell
.\ReplayLean.ps1 -Modules KSearch.Kemeny -PlanOnly
.\ReplayLean.ps1 -Modules FCProjection.Quarter -PlanOnly
.\ReplayLean.ps1 -Modules Core.FiveExact -PlanOnly
```

For a full replay, [build the shared Lean library](../../ddf-lean/README.md) first. From this directory, choose one or more targets. [Check.ps1](Check.ps1) imports the compiled modules directly.

```powershell
.\ReplayLean.ps1 -Modules KSearch.Kemeny
.\ReplayLean.ps1 -Modules FCSearch.Twenty,FCPositive.Survivors
.\ReplayLean.ps1 -Modules FCProjection.Quarter
.\ReplayLean.ps1 -Modules Core.FiveExact
```

[VerifyFrankl.ps1](VerifyFrankl.ps1) runs the separate native upper-bound search and certificate checks using Python and Clang++. For the compact seventeen-event reduction, run `lake build CompactN9` from [formal/ddf-lean](../../ddf-lean/). This opt-in target uses four production imports and sits outside the [default DDF audit](../../ddf-lean/ARCHITECTURE.md).
