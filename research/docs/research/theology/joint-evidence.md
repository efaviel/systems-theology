# What changes when we keep observations together?

[Study map](divinity.md) · [Grounding proofs](../../../formal/ddf-lean/DDF/Reality/GroundingObservations.lean) · [Switch proofs](../../../formal/ddf-lean/DDF/Reality/SwitchSeparation.lean) · [Exact calculator](../../../tools/research/marginals.py)

## A source can disappear in the averages

Choose a centre uniformly from three labelled beings. In one experiment the centre grounds both others. In another, both others ground the centre. All three beings exist, the orders are connected and well founded, and even taking the transitive closure changes nothing. **Every ordered edge occurs one third of the time in both experiments.** Yet every order in the first experiment has one root, and every order in the second has two.

A joint observation recovers what the separate frequencies lost. Ask if any one being grounds two distinct others in the *same* order. Every outward star passes and every inward star fails. A weighted sum of individual arrows with a single cutoff must fail somewhere. Adding its scores over the three outward orders gives the same total as adding them over the three inward orders. These are alternative models for checking a method, not a probability distribution assigned to universes by observation.

## The general test

On a labelled star with a **known** centre and at least two leaves, suppose we can ask whether one point is a strict ancestor of another. We know the probability of every conjunction of at most $r$ affirmative answers. The [full distribution](../../../formal/ddf-lean/DDF/Reality/GroundingObservations.lean#L490) and even just [the fraction of orders with one root](../../../formal/ddf-lean/DDF/Reality/GroundingObservations.lean#L502) are each identifiable exactly when $2r$ is at least the number of leaves.

A path from leaf A to leaf B requires the first edge to point in and the second to point out. To count two inward edges, subtract the inward-outward frequency from the single inward frequency. This also works with the rest of a conjunction held fixed. Repeating it recovers two orientations per question. Below the threshold every conjunction misses a leaf. Even and odd parity distributions then agree on every query but differ on unity. This counts how many answers must be recorded together, with access to all such joint frequencies. It does not bound the total number of questions or samples.

For $m>0$ binary observations write $S$ for the subset switched on. Suppose two distributions $p,q$ give exactly the same table whenever we omit one question, for **each** possible omission. Then

$$
p(S)-q(S)=(-1)^{|S|}\big(p(\varnothing)-q(\varnothing)\big).
$$

Indeed each one-bit move negates the difference, since the two cells merge into one observed cell. For any real target $f$, put $A(f)=\sum_S(-1)^{|S|} f(S)$. Its mean is recoverable for every such pair exactly when $A(f)=0$. The **largest possible difference** is

$$
\frac{2}{2^m}|A(f)|.
$$

The absolute differences over the whole table sum to at most two. The uniform distributions on even and odd subsets attain the bound. For a particular reference distribution $p$, the exact compatible line is $p(S)+(-1)^{|S|}t$, with $-\min_{S\text{ even}}p(S)\le t\le\min_{S\text{ odd}}p(S)$. Use the calculator for this narrower interval.

The binary marginal argument is a special case of familiar Fourier analysis on contingency tables. Compare [Barak and colleagues, Theorem 5](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/contingency.pdf#page=5). The Lean formalization proves the identity, upper bound, attaining laws and recovery criterion directly. The Python code also computes the interval for a given table.

### A scalable grounding test

On a labelled star with $m$ leaves reverse exactly the edges in $S$ toward its centre. With no inward edge, the centre is the sole root. With inward edges, exactly those leaves are roots. The event “one root” has alternating sum $1-m$, so the sharp gap in its frequency is $(m-1)/2^{m-1}$. With four leaves it is $3/8$. This test observes immediate edges. Additional ancestor queries can reveal the missing joint information. See **fan_unique**, **prevalence_bound** and **prevalence_sharp** in the [Lean source](../../../formal/ddf-lean/DDF/Reality/GroundingObservations.lean).

### Modal consistency and contingent creation

Write $R,E,S,D$ for positivity rigidity, domain expansion, domain shrinkage and distinct accessible worlds. The [existing classification](../../../formal/ddf-lean/DDF/FrontierDiscovery/QuantifiedModalOntologyAndHigherOrderCollapse.lean#L586) gives five consistent profiles out of sixteen. With both domain switches on, the two consistent corners have $R\ne D$. The two inconsistent corners give identical coordinate totals. Any additive threshold fails. The rule $D>R$ misses just one profile.

One interaction fixes all sixteen. The [new Lean proof](../../../formal/ddf-lean/DDF/Reality/SwitchSeparation.lean) shows that in a score of the form $A(R,E,S)+B(D,E,S)+kRD$ with higher scores accepted, the coefficient $k$ must be negative.

| Target | Exact test | Largest difference with matching triples |
| :-- | :-- | :-- |
| Consistency | $E+S+R+3D-4RD>2$ | $1/8$ |
| Allows a Godlike being with contingent creation | $D>R+E$ | $0$ |

Computing a label on a complete record and recovering its frequency from partial tables are different tasks. No assumption about the real-world frequency of a metaphysical position enters this experiment.

## A selection effect in the reading compiler

Fix the Creator reading of John 1. Record the two options at each of Mark 13:32, Matthew 24:36 and John 14:28 as bits in that order. Zero selects kenosis for the first two and economic subordination for the third. One selects agency for the first two and ontological subordination for the third. Compare the four submissions of even parity with the four of odd parity. Every pair of answers occurs once on each side.

| Submission panel | Accepted under the global rule | Accepted under the passage-specific rule |
| :-- | :-- | :-- |
| 000, 011, 101, 110 | 000 Creator | 000 Creator, 110 commissioned agent |
| 001, 010, 100, 111 | 111 commissioned agent | 001 and 111 commissioned agent |

The global rule accepts one submission on each side. **Pairwise balance before review and identical acceptance rates still allow opposite verdicts.** The [Lean check](../../../tools/research/ReadingCompletion.lean) runs all eight cases through both certified paths. These tests are about the compiler's response to chosen inputs. They assign no likelihood to a historical or christological claim.

The [replay](../text-to-logic/COMPILATION.md) lets us repeat the test for every restored input. Counts retain repeated reading IDs in different dossiers.

| Comparison | Global | Passage-specific |
| :-- | --: | --: |
| Inputs restored by at least one background | 262 | 336 |
| Even and odd panels accept the same positive count | 218 | 271 |
| Same positive count, different verdict distribution | 121 | 151 |
| Same positive count, unanimous opposite strict outcomes | 89 | 0 |
| Among accepted cases, separate single-answer frequencies can still hide different verdict distributions | 0 | 151 |

For every accepted completion on this register, the Mark and Matthew bits agree. The accepted table therefore reduces to Mark by John. An absent cell forces the whole table once both margins are known. With all four cells available, compare its diagonals. For the passage-specific John 1 case the two accepted panels each balance every single bit, yet their Creator shares are $1/2$ and $0$. The distinction between **submitted** and **accepted** records is essential when interpreting an archive.

## Reproduce and adapt

Run from the research directory.

```powershell
python -B -m tools.research.marginals
python -B -m unittest tools.research.test_marginals
python -B tools/research/compilation.py --replay
```

For your own binary table call `bounds(scores, law)` from the calculator. Use binary mask order and exact rational strings. Inspect the two attaining distributions before interpreting the interval. The register counts come from Python enumeration of the replay, while the abstract bounds, the 16-profile classification tests and the John 1 case have Lean proofs.

## What the OpenAI collection contributes

[Family 380](https://github.com/openai/math/blob/main/lean/docs/380.md) prompted the search for small witnesses of failed linear separation. The four-corner and three-centre certificates above use our existing definitions and direct proofs. [Family 119](https://github.com/openai/math/blob/main/lean/docs/119.md) studies information surviving independent bit flips on uniform inputs. A deliberate omission or a correlated editorial decision needs a different error model. [Family 229](https://github.com/openai/math/blob/main/lean/docs/229.md) offers a model for transmission down branching lines when its independence and channel assumptions are defensible. Its listed Lean scope covers three-state recovery above the threshold. The selected proof does not establish failure below it. [Family 365](https://github.com/openai/math/blob/main/lean/docs/365.md) gives a physical example in which full boundary observations fail to identify a hidden interior.

The [collection](https://github.com/openai/math) labels its manuscripts as research in progress. No OpenAI library code is required for this study. We inspected the statements and proof scopes, and independently compiled the DDF results.
