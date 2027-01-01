# Seven extensions per triple preserve Frankl-completeness

**Working paper · Elijah Faviel · Systems Theology Research Division · 31 December 2026**

[The combined working paper](../frankl-four-sets/README.md) gives the exact threshold at every order and contains a revised treatment of this result.

[Read the paper](paper.pdf) · [LaTeX source](main.tex) · [Integer checker](check.py) · [Lean certificates](lean/)

Replace each triple of a Frankl-complete system by four-sets made by adjoining one of at least *k* distinct points. At least *c* choices must be common to all the triples. For integers 0 ≤ *c* ≤ *k* and *k* ≥ 1, the universal guarantee of Frankl-completeness holds exactly when **3k + 2c ≥ 21**.

| Choices per triple | Common choices required for a universal guarantee |
| --- | --- |
| 7 or more | 0 |
| 6 | 2 |
| 5 | 3 |
| 1 through 4 | Even sharing every choice can fail |

A choice may be a point of another triple. A guarantee below the line can fail already for three triples sharing a pair. The extension may have an abundant auxiliary point. The paper leaves open the general union-closed sets conjecture and the exact four-set threshold for all orders.

## Reproduce the checks

Run `python -B check.py` from this directory with Python 3.10 or later and assertions enabled. It uses the standard library, parses the displayed incidence masses in the TeX source and checks the following.

* 471 connected one-triple extensions of the seven shapes, 20,546 local inequalities and 3,754 tests for common leaves.
* All exceptions to the common-leaf inequality and the arithmetic needed to pay for them.
* Four explicit examples with parameter pairs (6, 0), (6, 1), (5, 2) and (4, 4). Exact counts come from small coordinate sets and a count of the possible auxiliary tags.

## Lean coverage

In the [DDF Lean project](../../formal/ddf-lean/) build `lake build DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny` with its pinned Lean toolchain. From this paper's directory run `pwsh -NoProfile -File replay-lean.ps1`. The replay uses the existing DDF build and writes its own outputs under the repository build directory.

* [SharpSeven](lean/SharpSeven.lean) proves the seven-leaf price inequalities. [CommonPrice](lean/CommonPrice.lean) and [PooledPrice](lean/PooledPrice.lean) verify the additional finite estimates, using the same allocations up to scaling. [CommonExclusivity](lean/CommonExclusivity.lean) checks that receiving endpoints can be kept disjoint under its stated hypotheses.
* [Cylinder](lean/Cylinder.lean) and [PrivateLeaves](lean/PrivateLeaves.lean) give strict separators and deficient extensions for two six-private-leaf examples using the DDF definitions.
* The proof of the universal criterion combines written arguments and finite checks. The entire theorem has not been formalized in Lean.

Build the manuscript by running `pdflatex main.tex` twice. OpenAI Codex assisted with mathematical exploration, proof development, testing and drafting under the author's direction. See the paper for references and the distinction between this question and the [earlier four-set threshold paper](../frankl-four-set-threshold/).
