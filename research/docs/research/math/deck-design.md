# How much of a six-point causal order should we record?

[Discrete mathematics](README.md) · [Exact calculator](../../../tools/research/deck_design.py) · [Independent checks](../../../tools/research/test_deck_design.py)

Two orders on ten events have identical directed five-decks. Adding a least and a greatest event gives a second comparison on twelve events. For either pair, **one bit captures all the discrimination available from one random six-point card**. The best report changes when we draw more cards.

| Independent draws | Smallest number of possible reports per draw | Bits per report at fixed width |
| :-- | --: | --: |
| One | 2 | 1 |
| Two | 7 | 3 |
| Three or more | 10 | 4 |

Here the two orders are equally likely and each classification error has the same cost. Each draw independently chooses a uniform six-element subset. Vertices carry no labels across draws. The same deterministic report function runs on each card, and the final decision can use all reports together. The table matches the best decision using the complete directed cards, even though our reports ignore time direction.

## Why parity is optimal for one draw

Use the [two rows of slots](../../../formal/ddf-explorations/ThreeProblems/Core/FiveDeck.tex#L115) from the five-deck construction. The interior comparability graph is a complete bipartite graph with two paths removed. Their sizes are 5 and 5 for A, 4 and 6 for B. The [original parity argument](connected-five-invariant-causal-set-decks.md#L229) also gives an upper bound on every test.

In the general construction there are $k+1$ levels. A card of size $k+1$ that misses an interior level has an exact directed match on the other side. Exchange the rows below the first missing level and keep any exterior points fixed. Only cards choosing one interior slot at every level remain. There are $2^{k-1}$ per order because the two end slots are fixed. The end rows differ in A and agree in B. The parity of the number of changes between rows therefore differs. Each row change restores one comparison, so the two groups have opposite comparison parity.

Let $N$ denote the total number of cards on each side. A test can gain at most $2^{k-1}/N$ in probability from the unmatched cards, and parity attains that bound. Thus the full directed distributions have exactly this total variation distance. This argument permits common exterior orders placed entirely below or above the interior. Only the denominator changes.

For $k=5$, the even counts are 84 versus 100 out of 210, or 424 versus 440 out of 924 after capping. Optimal success with equal priors is $(1+\mathrm{TV})/2$, about 53.81% and 50.87% respectively. A test that separates complete decks can still be weak on a random card.

**Complete-deck robustness.** The multiset intersection misses 16 cards on each side. Changing one entry costs one substitution. Triangle inequality keeps the two possible observations disjoint through seven substitutions per deck. At eight, take the intersection and add eight surplus cards from each side. Either deck can produce that observation. With deletions alone, the first ambiguous observation comes after sixteen deletions on each side.

## A score using at most four events per term

On a six-point card join every comparable pair by an undirected edge, including transitive comparisons. Let $d_i$ be the degree of event $i$. Compute

$$
S=\sum_{\{i,j\}\in E}(2d_i d_j-1).
$$

This counts length-three walks, allowing repeated vertices, then subtracts the edge count. Choose the oriented central edge and one neighbor at each end. Each walk uses two to four distinct vertices, so the complete four-deck of the card determines the score. For a walk using $j$ vertices, divide its multiplicity across four-point restrictions by $\binom{6-j}{4-j}$.

The [enumeration](../../../tools/research/deck_design.py#L116) checks every directed class in the union of the two decks. There are 34 classes on the interiors and 81 after capping. Identifying a card with its time reverse leaves 21 and 47 classes. The following table gives the same likelihood ratio for every directed card with a given score, in both comparisons.

| Index | Score on the card | Counts in A and B, combined over the row | Likelihood ratio A/B |
| --: | :-- | :-- | :-- |
| 0 | 14 or 112 | 0 and 6 | 0 |
| 1 | 56 | 8 and 11 | 8/11 |
| 2 | 50 | 20 and 26 | 10/13 |
| 3 | 42 | 8 and 9 | 8/9 |
| 4 | All other observed scores | 110 each, or 824 each after capping | 1 |
| 5 | 27 | 16 and 14 | 8/7 |
| 6 | 29 | 5 and 4 | 5/4 |
| 7 | 75 | 24 and 18 | 4/3 |
| 8 | 33 or 83 | 18 and 12 | 3/2 |
| 9 | 153 | 1 and 0 | Infinite |

Recording the index preserves likelihoods up to a common factor for any prior and any number of independent draws. To decide under equal priors, multiply the A counts and B counts separately and compare. A sequence containing both an A-only and a B-only card has probability zero in both models.

**Four is sharp for this information.** An alternately oriented six-vertex path and a four-cycle disjoint from an edge have identical directed three-decks. Each has four empty triples, twelve one-edge triples and two forks in each direction. Their scores are 27 and 29, with different odds. No function of the full three-deck can recover both likelihoods. Even for equal priors this loss matters on a third draw, as the next test shows.

## Why seven reports become ten

If two sequences with strictly opposite optimal decisions receive identical reports, aggregating them strictly reduces total variation. Order the ten indices by the table's likelihood ratio. To prove a cut before index $i$ is mandatory, append the same observations to any index on either side. A suffix giving strictly opposite decisions at $i-1$ and $i$ works all the way to both extremes by monotonicity.

| Number of draws | Mandatory cuts before these indices | Corresponding suffix indices, in order |
| :-- | :-- | :-- |
| Two | 1, 2, 3, 5, 7, 8 | 8, 7, 5, 3, 2, 1 |
| Three | 1, 2, 3, 4, 5, 6, 7, 8, 9 | (4,8), (3,8), (2,8), (1,8), (1,6), (1,5), (2,4), (1,4), (1,1) |

For instance, append indices 1 and 5. Their ratio is $64/77$. Multiplying by $8/7$ favors B while multiplying by $5/4$ favors A. This separates the two cards with the same three-deck.

Six mandatory cuts require seven different reports even if a report can group nonconsecutive indices. For two draws the groups **0 | 1 | 2 | 3,4 | 5,6 | 7 | 8,9** attain the bound. The [certificate](../../../tools/research/deck_design.py#L173) checks exact product distances before and after grouping. All nine cuts become mandatory for three draws. Extra observations of index 4 preserve each strict comparison, proving the result for every longer sequence.

## If the recorder has only one bit

The bit that reports indices 0 through 3 as a hit has counts 36 and 52 in both comparisons. It accepts five reversal classes. This ties parity for one draw and beats it for two. The [subset calculation](../../../tools/research/deck_design.py#L141) starts at (0,0) and either adds or skips each reversal class's pair of multiplicities. It reaches 5,289 count pairs on the interiors and 28,137 after capping. For each pair the number of hits has a binomial distribution under each candidate. Exact comparison of those two distributions gives the following distances.

| Two draws | Repeated parity | Best repeated bit | Complete cards |
| :-- | --: | --: | --: |
| Ten events | 944/11025 | 1328/11025 | 1418/11025 |
| Twelve events | 328/17787 | 160/4851 | 3565/106722 |

On three draws from the ten-event orders, dropping score 42 gives the optimum bit with counts 28 and 43. For the twelve-event orders the 36 and 52 test stays optimal. The one-bit optimization covers fixed deterministic reversal-invariant reports. Adaptive tests and sampling without replacement are separate experiments.

From the research directory, run `python -B tools/research/deck_design.py` and `python -B -m unittest tools.research.test_deck_design`. The tests read the [original pair](../../../formal/ddf-explorations/ThreeProblems/Core/FiveDeckAudit.py#L130) independently and enumerate every permutation for each new card type. The calculations concern these specified finite orders. They leave general six-deck reconstruction and physical sampling of spacetime open.
