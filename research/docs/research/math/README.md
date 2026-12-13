# Discrete mathematics

[What to report on a six-event card](deck-design.md) studies the minimum alphabet that preserves discrimination. Compare [joint ancestor queries](../theology/joint-evidence.md) and [exact recovery from multiple carriers](../theology/divine-knowledge.md#from-carriers-to-information).

[Research library](../README.md) · [Mathematics by result](../library/MAT.md) · [Exploration catalog](../../../formal/ddf-explorations/ThreeProblems/README.md)

## Kemeny’s constant

Start with the [paper](../../../papers/kemeny-conjecture-3-13/main.tex) for the proof strategy and the [long proof guide](breen-conjecture-3-13-complete-lean4-proof.md) for the original calculations. The [search theorem](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/SharpMoves.lean) settles a separate algorithmic question. On a canonical connected threshold code of order at least four, try the legal single flips and, if possible, move the first one one place left while preserving canonical connectivity. Every maximal strictly improving walk reaches a global optimum. The proof allows ties between optima. The only tie occurs at 21. From 247 on the optimal clique size is one plus the integer square root of 2n − 9, and the rule fails at 246. The [priority review](../../../papers/kemeny-conjecture-3-13/README.md) identifies the earlier public proofs. The new distribution calculation and its sharp rate are in the paper.

At order five the code `00101` scores 85/24. Each single flip allowed by the model makes it worse. The extra move to `01001` gives 11/3, an improvement of 1/8. Inspect `escape` for why the extra move works at every suboptimal single-flip trap and `sharp_five` for the witness. Use the [exact calculator](../../../formal/ddf-explorations/ThreeProblems/KSearch/SharpMoves.py) to search for further traps. A finite census cannot establish uniqueness over all orders. An upper bound on the length of the longest improving path would sharpen termination.

## Causal sets

The [paper](../../../papers/causal-set-higher-decks/main.tex) and [proof guide](connected-five-invariant-causal-set-decks.md) distinguish a collision of measured invariants from isomorphism of orders. The [reversal proof](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/FiveCardReversal.lean) concerns the ability to detect reversal. The [seventeen-event reduction](../../../formal/ddf-explorations/ThreeProblems/CompactN9.lean) is a separate Lake target.

[Repeated reporting](../../../papers/lossless-repeated-reports/main.tex) takes the first indistinguishable orders and changes the question. Given a sequence of six-point draws, how many possible reports per draw preserve the best decision? The [Lean proof](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/RepeatedReports.lean) checks the sign test, local graph criterion, equal-gap condition and a three-symbol family with arbitrarily many decreases in the minimum. [Exact examples](../../../papers/lossless-repeated-reports/examples.py) enumerate unrestricted partitions.

### Exact range for a single five-deck

Give a researcher the multiset of induced orders on every five-element subset. Keep the arrows and the number of occurrences of each card. Forget the labels. At what size could two different orders have exactly that record?

| Underlying order | Every order is recovered, including direction | An ambiguous pair exists at every size starting at |
| :-- | :-- | :-- |
| Finite strict order | 5 to 9 points | 10 |
| With a least and a greatest point | 5 to 11 points | 12 |
| With both bounds, five global invariants and connected interiors | 5 to 11 points | 12 |

The [exploration proof](../../../formal/ddf-explorations/ThreeProblems/Core/FiveExact.lean) checks the exact thresholds. [FiveSpectrum](../../../formal/ddf-explorations/ThreeProblems/Core/FiveSpectrum.lean) extends ambiguity to every subsequent size, even allowing reversal as an equivalence. The last row follows by combining the same lower bound with a stronger construction. The production [reversal theorem](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/FiveCardReversal.lean) asks a different question about reversing one order with a specified shape.

**Why the extra degree data disappeared.** A rooted observation with four other sampled points fits on a five-point card. Expanding a fourth power of a linear combination of in-degree and out-degree counts precisely such observations, including repeated samples. Double counting recovers the total from the cards. The previous fifth power exceeded this budget. [DeckPower](../../../formal/ddf-explorations/ThreeProblems/Core/DeckPower.lean) proves the counting identity at every power below the card size. The fourth power plus three other scores suffices to separate every representative. The main proof now includes the more general [mixed-product theorem](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/FiveCardReversal.lean) for products of fewer than k affine degree factors. An [independent census](../../../papers/causal-set-higher-decks/five_deck.py) generates the orders without stored tables.

The final two tables have 16,999 and 183,231 rows. These counts agree with [Brinkmann and McKay's inventory, Table 1](https://users.cecs.anu.edu.au/~bdm/papers/posets.pdf#page=10). The Lean coverage argument checks extensions of smaller orders and does not assume the published counts. Ten pairs in the larger table still tie on three scores. A statistic of individual cards separates them. All 99 computational batches passed strict Lean checks using the existing coverage objects. The exploration sources and their axiom reports remain separate from the production DDF audit.

**A direct way to tell the first ambiguous pair apart.** Inspect all six-point cards and count those containing an even number of comparable pairs. The two ten-point orders give 84 and 100. The twelve-point orders with bounds give 424 and 440. Reversal cannot change that number. This test distinguishes the displayed examples. It leaves the first collision size for the six-deck open.

Read the [three-page argument](../../../formal/ddf-explorations/ThreeProblems/Core/FiveDeck.tex), then use the [replay commands](../../../formal/ddf-explorations/ThreeProblems/README.md#reproduce-the-five-card-result). The [independent census](../../../formal/ddf-explorations/ThreeProblems/Core/FiveDeckAudit.py) computes full multiplicities. It reuses the coverage rows for the larger sizes and bypasses the four separating scores.

## Union-closed families and the frontier

Start with [The Frankl-complete threshold for four-sets](../../../papers/frankl-four-set-threshold/main.tex). The [main Lean result](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCProjection/Quarter.lean) supplies all finite certificates. The [proof index](../../../papers/frankl-four-set-threshold/FourSetResults.lean) lists 24 precise statements, including the semantic threshold, the limit, a linear error estimate and a stability bound. The [three-problem study](open-problems-frankl-causal-decks-kemeny.md) retains the older calculations and finite questions.

### What the quarter means

For a family of distinct four-subsets on n labels, how many sets force every finite union-closed extension to have some original support point in at least half its members? The [definition](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/OpenCombinatoricsCausalDecksAndKemeny.lean) uses one more than the greatest size admitting a strict separator. The theorem `fc_four_forcing_threshold` relates that integer to actual extensions. The answer is $n^2/4+O(n)$. The error coefficient is explicit and large. This leaves the exact value at ten points and the general union-closed sets conjecture separate.

The mechanism is an ordering. Group blocks by a triple and the last point that completes it. A [charging argument](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCProjection/PairDegree.lean) controls the blocks that lack a frequent triple. [Counting intersecting triples](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCProjection/ExceptionalCounts.lean) bounds the number of exceptional configurations by 432 times the number of heavy triples. After these deletions, a point in position j, counting from zero, completes at most j/2 triples. Summing gives the leading constant.

**What near equality predicts.** For a non-forcing family of size at least $n^2/4-An$, one ordering makes the sum of absolute errors between the actual counts and j/2 at most $(2C+A-1/4)n$, where $C=1,089,110,352$. The [profile theorem](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCProjection/Quarter.lean) is named `last_point_profile`. The same order works for every prefix. A uniformly chosen block lies entirely in the first fraction u of the points with probability tending to $u^2$.

[Liu, Section 7](https://doi.org/10.5281/zenodo.22734469) asks for the normalized limit after settling the order of growth. [Long’s Theorem 2](https://hexagonmath.org/pdf/2612.01186v1) improves the coefficient for the light blocks. The formal proof uses a self-contained estimate. The [exploratory argument](../../../formal/ddf-explorations/ThreeProblems/Core/Quarter.tex) obtained the earlier logarithmic loss and has been superseded for the asymptotic bound.
