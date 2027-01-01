# The exact Frankl-complete threshold for four-sets and all extremal families

**Preprint** · Elijah Faviel · Systems Theology Research Division

Manuscript dated 31 December 2026. Posted on Hexagon and aiXiv on 1 January 2027.

[Read the paper](paper.pdf) · [Hexagon 2701.00259v1](https://hexagonmath.org/2701.00259) · [aiXiv 2701.00051](https://aixiv.online/abs/2701.00051) · [LaTeX](main.tex) · [Run the computational checks](checks/run.ps1) · [Lean proofs](lean/) · [Check the five inputs to `seeds13`](SEEDS13.md)

**The main argument takes 18 pages.** Page 2 states both main theorems. The example and linked guide on page 3 show how to recover an entire family from its first four labels and its restriction to the remaining labels. Pages 19–99 contain the technical appendices. References are on page 100.

How many distinct four-element sets on $n$ labels guarantee that, in every finite union-closed family containing them, some point from their support occurs in at least half the sets? The extension can use any number of extra labels.

This paper gives a computer-assisted proof of the following formula for $n\ge 5$.

$$
F(n)=\frac{n(n-3)+\Delta_{n\bmod4}}4,
\qquad (\Delta_0,\Delta_1,\Delta_2,\Delta_3)=(8,10,10,12).
$$

Here $F(n)$ is one more than the maximum size of a non-Frankl-complete family of distinct four-sets on $n$ labels. Unused labels are allowed.

| Labels | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Threshold | 5 | 7 | 10 | 12 | 16 | 20 | 25 | 29 | 35 | 41 | 48 | 54 |

The recurrence $F(n+4)=F(n)+2n+1$ starts at $n=5$. In residue classes 0, 1, 2 and 3, the formula starts at 8, 5, 6 and 7 respectively. The general union-closed sets conjecture remains open.

## Reading the argument

1. [The allocation inequality](allocation.tex) accounts for missing unions when a triple has enough four-set extensions. The [sharp universal cutoff](checks/local/main.tex) is seven. When every triple of a Frankl-complete triple system has at least $k$ extensions and at least $c$ are common to all, the exact guarantee is $3k+2c\ge21$ for integers $k\ge1$ and $0\le c\le k$.
2. [Deleting one block](counts.tex) turns smaller lists into short upper-bound proofs. For example, twenty non-FC blocks on ten labels would require $7$ to divide $40$. The [eleven-label classification](unique.tex) leaves one non-FC family of size 24 up to relabeling.
3. The [twelve-label calculation](checks/twelve/README.md) gives 29. With the nine-, ten- and eleven-label values this suffices for all larger orders. A [second check at thirteen](checks/thirteen/main/thirteen.tex) gives 35 by a different last step.
4. The [local theorem](checks/density/start.tex) uses four lower bounds. For $n\ge13$, if each choice of one, two, three or four labels meets at least $7,n-2,n+3,2n-6$ blocks respectively, the family is Frankl-complete. The proof uses fixed local allocations and their finite arithmetic checks. [Examples](checks/density/FourthFloor.tex) show the fourth bound is sharp at every such order. The [induction](outlook.tex) applies this theorem to a smallest failure.
5. The [first-block theorem](checks/structure/density_prefix.tex) and [small orders](classification.tex) reduce every maximum family on at least nine labels to [one of nine seeds](checks/structure/small_maxima.tex). The [classification proof](reconstruction.tex) also gives reconstruction from pairs. A [separate stabilization proof](stabilization.tex) works independently of the small catalogues.
6. [Witnesses](witness.tex) need at most seventeen extra labels for every maximum family, with equality only for the [six-label example 6b](checks/structure/seventeen.tex). Its smallest witness by number of sets has 1,380,353 sets and needs at least 77 extra labels. Projecting any witness for 6b onto the original six labels and at most sixteen others loses at least 12,840 distinct sets. The projection question was inspired by [hemdadlani's loss argument](https://github.com/hemdadlani/LeanProofs/blob/f93d858142dd31b0bf35bca39cfb0457699529cd/preprints/Frankl/SevenLosses.md). The proof here uses the structure of the slices of 6b.
7. The [mixed calculation](checks/mixed/mixed.tex) and [tradeoff theorem](checks/mixed/MixedProfile.tex) give all possible counts of triples and four-sets in a non-FC family. For example, fifteen labels allow 47 four-sets with six triples, or 45 with seven.

## How many largest examples are there?

Pick one of the nine seeds. A step adds four new labels $a,b,x,c$, the set $abxc$, and both $abxj$ and $abcj$ for each old label $j$. The two triples with every possible fourth label identify the last step uniquely. Thus each row below also counts the types at every order obtained by adding multiples of four.

| Seed order $h$ | Types up to relabeling | Labeled families $A(h)$ |
| --- | --- | --- |
| 5 | 1 | 5 |
| 6 | 4 | 795 |
| 7 | 1 | 210 |
| 8 | 3 | 10,080 |

At $n=h+4k$ the labeled count is $n!A(h)/(4^k h!)$. Pair counts determine every block on the labeled set. At fixed order, just the number of pairs occurring exactly twice distinguishes the types.

## Computational evidence and dependencies

Run the following command in PowerShell from the directory containing this README. It uses Python 3.10 or later, a C++20 compiler (default `clang++`, configurable with `CXX`), and standard libraries. Leave Python assertions enabled. It checks the shared inputs and rebuilds all seven C++ verifiers. Temporary files stay in this checkout.

~~~powershell
pwsh -NoProfile -File checks/run.ps1
~~~

The supplement replays the integer certificates and the finite enumerations offline. In particular it checks the [upper lists on eight to ten labels](checks/bases/README.md), the [unique 24-block family](checks/replay/README.md), the [two-star calculation](checks/twelve/stars/README.md), the [local allocations for propagation](checks/density/), the [twelve-label equality search](checks/twelve/pair/eq28.tex), the [seed and witness calculations](checks/structure/), and the [mixed-rank certificates](checks/mixed/). The scripts do not prove the written reductions or validate the completeness of the starting catalogues.

The small cases use the seven-label classification and the eight-label classification from nine blocks onward in [M. Liu's paper](https://hexagonmath.org/pdf/2612.04284v2). The 309 and 68 input rows are taken from [Liu's certificate index](https://github.com/michaeliu4/frankl-complete-four-sets/blob/17002022f9bb033fb6b40e7b5d1484e78ceb0ac2/fc49/certificate_index.json). Liu's license accompanies the data. To check the extraction separately, supply that index to `python -B checks/compare_liu.py path/to/certificate_index.json checks/bases/data --copies checks`. The seven-leaf and mixed results use [Long's classification of triples](https://hexagonmath.org/2612.06648v2). The paper identifies the separate inputs for each proof.

## Lean coverage

The [verification table](SEEDS13.md) links each of the five hypotheses of `seeds13` to its proof and the relevant checks. In [CriticalThreshold.lean](lean/CriticalThreshold.lean#L198-L200), the final induction takes one incidence criterion and four upper bounds for 9 through 12 labels. Lean derives the exact threshold and its least starting indices from those inputs. The paper and the finite computations establish the inputs outside Lean.

The 34 Lean modules also cover selected local inequalities and constructions, deletion and lift arguments. [UniversalThreshold.lean](lean/UniversalThreshold.lean) gives a separate route from 10 through 13 with its own explicit hypotheses. [OrderedClasses.lean](lean/OrderedClasses.lean) derives the transfer of isomorphism classes given a first-block classification. [PairLift.lean](lean/PairLift.lean) and [PairCounts.lean](lean/PairCounts.lean) handle weighted recovery and the pair-count recurrence for ordered lifts. There is no end-to-end Lean proof in this release.

Use the pinned toolchain in [the DDF Lean project](../../formal/ddf-lean/). From the paper directory run

~~~powershell
Push-Location ../../formal/ddf-lean
lake build DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.Quadratic DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Embedding
Pop-Location
pwsh -NoProfile -File replay-lean.ps1
~~~

## Manuscript

Compile `main.tex` with pdfLaTeX three times, with the job name `paper`. Run from this directory to resolve the included files. The [published Paper 7](https://hexagonmath.org/2612.13118v1) and the preliminary [local](../frankl-four-set-local-thresholds/) and [ten-point](../frankl-four-sets-ten-points/) papers remain available separately. This paper combines and extends those results.

OpenAI Codex contributed mathematical arguments, counterexample searches, computational proofs and drafting under the author's direction.
